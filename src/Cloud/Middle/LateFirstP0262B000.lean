import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0262B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LLL : Box := [(14148475504056880,15327515129394953),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit

def boxR00LLR : Box := [(15327515129394953,16506554754733027),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LLRL : Box := [(15327515129394953,16506554754733027),(113187804032455044,120262041784483484),(0,7074237752028440),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRL : EfficientHigh.check ruleR00LLRL boxR00LLRL = true := by decide +kernel

theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRL boxR00LLRL).symm.trans geometryR00LLRL) hit

def boxR00LLRR : Box := [(15327515129394953,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done) .done)

theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := by decide +kernel

theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRR boxR00LLRR).symm.trans geometryR00LLRR) hit

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 2 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-19037877553598949,-18357953355256130),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(0,14148475504056880),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RRLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRLL : EfficientHigh.check ruleR00RRLL boxR00RRLL = true := by decide +kernel

theorem areaR00RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLL boxR00RRLL).symm.trans geometryR00RRLL) hit

def boxR00RRLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR00RRLR : EfficientHigh.check ruleR00RRLR boxR00RRLR = true := by decide +kernel

theorem areaR00RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRLR boxR00RRLR).symm.trans geometryR00RRLR) hit

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRL 2 hit with left | right
  · exact areaR00RRLL p w left
  · exact areaR00RRLR p w right

def boxR00RRR : Box := [(17685594380071100,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-18357953355256130,-17678029156913310),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(201934201531889,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (262,96,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨30881826399331328,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨9182787677757952,[2, 1, 11, 6, 4, 12, 9]⟩,.terminal⟩,⟨⟨31992979960838656,[9, 2, 5, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (262,101,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(15327515129394953,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(0,2908601180461260),(-9698210684862450,-5439393586742557),(0,2999805197811006)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (262,122,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(-269090077735388,0),(-13598483966856393,-10878787173485114),(455853633706501,4230842898962489),(-5439393586742557,-2719696793371279),(0,2805308781135711)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (262,127,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RRLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := by decide +kernel

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit

def boxR04RRLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RRLRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04RRLRL : EfficientHigh.check ruleR04RRLRL boxR04RRLRL = true := by decide +kernel

theorem areaR04RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRL boxR04RRLRL).symm.trans geometryR04RRLRL) hit

def boxR04RRLRR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-2152720621883098,-1614540466412324),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RRLRR : EfficientHigh.check ruleR04RRLRR boxR04RRLRR = true := by decide +kernel

theorem areaR04RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLRR boxR04RRLRR).symm.trans geometryR04RRLRR) hit

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLR 6 hit with left | right
  · exact areaR04RRLRL p w left
  · exact areaR04RRLRR p w right

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 5 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (262,129,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit

def boxR05LLR : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRR : EfficientHigh.check ruleR05LLRR boxR05LLRR = true := by decide +kernel

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRR boxR05LLRR).symm.trans geometryR05LLRR) hit

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 1 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRL : EfficientHigh.check ruleR05LRLRL boxR05LRLRL = true := by decide +kernel

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRL boxR05LRLRL).symm.trans geometryR05LRLRL) hit

def boxR05LRLRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRRLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRLRRLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRLRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRRLLLL : EfficientHigh.check ruleR05LRLRRLLLL boxR05LRLRRLLLL = true := by decide +kernel

theorem areaR05LRLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLLLL boxR05LRLRRLLLL).symm.trans geometryR05LRLRRLLLL) hit

def boxR05LRLRRLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRRLLLR : EfficientHigh.check ruleR05LRLRRLLLR boxR05LRLRRLLLR = true := by decide +kernel

theorem areaR05LRLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLLLR boxR05LRLRRLLLR).symm.trans geometryR05LRLRRLLLR) hit

theorem areaR05LRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRLLL 6 hit with left | right
  · exact areaR05LRLRRLLLL p w left
  · exact areaR05LRLRRLLLR p w right

def boxR05LRLRRLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRRLLR : EfficientHigh.check ruleR05LRLRRLLR boxR05LRLRRLLR = true := by decide +kernel

theorem areaR05LRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLLR boxR05LRLRRLLR).symm.trans geometryR05LRLRRLLR) hit

theorem areaR05LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRLL 7 hit with left | right
  · exact areaR05LRLRRLLL p w left
  · exact areaR05LRLRRLLR p w right

def boxR05LRLRRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRRLRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRRLRL : EfficientHigh.check ruleR05LRLRRLRL boxR05LRLRRLRL = true := by decide +kernel

theorem areaR05LRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLRL boxR05LRLRRLRL).symm.trans geometryR05LRLRRLRL) hit

def boxR05LRLRRLRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRRLRR : EfficientHigh.check ruleR05LRLRRLRR boxR05LRLRRLRR = true := by decide +kernel

theorem areaR05LRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLRR boxR05LRLRRLRR).symm.trans geometryR05LRLRRLRR) hit

theorem areaR05LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRLR 7 hit with left | right
  · exact areaR05LRLRRLRL p w left
  · exact areaR05LRLRRLRR p w right

theorem areaR05LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRL 5 hit with left | right
  · exact areaR05LRLRRLL p w left
  · exact areaR05LRLRRLR p w right

def boxR05LRLRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRLRRRL : FullHigh.Rule := .corner [⟨⟨55495326603190528,[2, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨16562267434737408,[0, 2, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRLRRRL : EfficientHigh.check ruleR05LRLRRRL boxR05LRLRRRL = true := by decide +kernel

theorem areaR05LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRRL boxR05LRLRRRL).symm.trans geometryR05LRLRRRL) hit

def boxR05LRLRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRLRRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRLRRRRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRLRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRRRRLL : EfficientHigh.check ruleR05LRLRRRRLL boxR05LRLRRRRLL = true := by decide +kernel

theorem areaR05LRLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRRRLL boxR05LRLRRRRLL).symm.trans geometryR05LRLRRRRLL) hit

def boxR05LRLRRRRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRLRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRLRRRRLR : EfficientHigh.check ruleR05LRLRRRRLR boxR05LRLRRRRLR = true := by decide +kernel

theorem areaR05LRLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRRRLR boxR05LRLRRRRLR).symm.trans geometryR05LRLRRRRLR) hit

theorem areaR05LRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRRRL 6 hit with left | right
  · exact areaR05LRLRRRRLL p w left
  · exact areaR05LRLRRRRLR p w right

def boxR05LRLRRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRRRRR : EfficientHigh.check ruleR05LRLRRRRR boxR05LRLRRRRR = true := by decide +kernel

theorem areaR05LRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRRRR boxR05LRLRRRRR).symm.trans geometryR05LRLRRRRR) hit

theorem areaR05LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRRR 7 hit with left | right
  · exact areaR05LRLRRRRL p w left
  · exact areaR05LRLRRRRR p w right

theorem areaR05LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRR 5 hit with left | right
  · exact areaR05LRLRRRL p w left
  · exact areaR05LRLRRRR p w right

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRR 3 hit with left | right
  · exact areaR05LRLRRL p w left
  · exact areaR05LRLRRR p w right

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 2 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 1 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(16506554754733027,17685594380071100),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRL : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRL : EfficientHigh.check ruleR05LRRL boxR05LRRL = true := by decide +kernel

theorem areaR05LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRL boxR05LRRL).symm.trans geometryR05LRRL) hit

def boxR05LRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR05LRRRL : EfficientHigh.check ruleR05LRRRL boxR05LRRRL = true := by decide +kernel

theorem areaR05LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRL boxR05LRRRL).symm.trans geometryR05LRRRL) hit

def boxR05LRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRRLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRRRRLLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRLLLL : EfficientHigh.check ruleR05LRRRRLLLL boxR05LRRRRLLLL = true := by decide +kernel

theorem areaR05LRRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLLLL boxR05LRRRRLLLL).symm.trans geometryR05LRRRRLLLL) hit

def boxR05LRRRRLLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRRRRLLLR : EfficientHigh.check ruleR05LRRRRLLLR boxR05LRRRRLLLR = true := by decide +kernel

theorem areaR05LRRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLLLR boxR05LRRRRLLLR).symm.trans geometryR05LRRRRLLLR) hit

theorem areaR05LRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRLLL 6 hit with left | right
  · exact areaR05LRRRRLLLL p w left
  · exact areaR05LRRRRLLLR p w right

def boxR05LRRRRLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRLLR : EfficientHigh.check ruleR05LRRRRLLR boxR05LRRRRLLR = true := by decide +kernel

theorem areaR05LRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLLR boxR05LRRRRLLR).symm.trans geometryR05LRRRRLLR) hit

theorem areaR05LRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRLL 7 hit with left | right
  · exact areaR05LRRRRLLL p w left
  · exact areaR05LRRRRLLR p w right

def boxR05LRRRRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRRLRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRRRRLRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRLRLL : EfficientHigh.check ruleR05LRRRRLRLL boxR05LRRRRLRLL = true := by decide +kernel

theorem areaR05LRRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLRLL boxR05LRRRRLRLL).symm.trans geometryR05LRRRRLRLL) hit

def boxR05LRRRRLRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRRRRLRLR : EfficientHigh.check ruleR05LRRRRLRLR boxR05LRRRRLRLR = true := by decide +kernel

theorem areaR05LRRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLRLR boxR05LRRRRLRLR).symm.trans geometryR05LRRRRLRLR) hit

theorem areaR05LRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRLRL 6 hit with left | right
  · exact areaR05LRRRRLRLL p w left
  · exact areaR05LRRRRLRLR p w right

def boxR05LRRRRLRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LRRRRLRR : EfficientHigh.check ruleR05LRRRRLRR boxR05LRRRRLRR = true := by decide +kernel

theorem areaR05LRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRLRR boxR05LRRRRLRR).symm.trans geometryR05LRRRRLRR) hit

theorem areaR05LRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRLR 7 hit with left | right
  · exact areaR05LRRRRLRL p w left
  · exact areaR05LRRRRLRR p w right

theorem areaR05LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRL 5 hit with left | right
  · exact areaR05LRRRRLL p w left
  · exact areaR05LRRRRLR p w right

def boxR05LRRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRRL : EfficientHigh.check ruleR05LRRRRRL boxR05LRRRRRL = true := by decide +kernel

theorem areaR05LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRL boxR05LRRRRRL).symm.trans geometryR05LRRRRRL) hit

def boxR05LRRRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LRRRRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LRRRRRRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRRRRRRLL : EfficientHigh.check ruleR05LRRRRRRLL boxR05LRRRRRRLL = true := by decide +kernel

theorem areaR05LRRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRRLL boxR05LRRRRRRLL).symm.trans geometryR05LRRRRRRLL) hit

def boxR05LRRRRRRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LRRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRRRRRRLR : EfficientHigh.check ruleR05LRRRRRRLR boxR05LRRRRRRLR = true := by decide +kernel

theorem areaR05LRRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRRLR boxR05LRRRRRRLR).symm.trans geometryR05LRRRRRRLR) hit

theorem areaR05LRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRRRL 6 hit with left | right
  · exact areaR05LRRRRRRLL p w left
  · exact areaR05LRRRRRRLR p w right

def boxR05LRRRRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05LRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRRRR : EfficientHigh.check ruleR05LRRRRRRR boxR05LRRRRRRR = true := by decide +kernel

theorem areaR05LRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRRR boxR05LRRRRRRR).symm.trans geometryR05LRRRRRRR) hit

theorem areaR05LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRRR 7 hit with left | right
  · exact areaR05LRRRRRRL p w left
  · exact areaR05LRRRRRRR p w right

theorem areaR05LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRR 5 hit with left | right
  · exact areaR05LRRRRRL p w left
  · exact areaR05LRRRRRR p w right

theorem areaR05LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRR 3 hit with left | right
  · exact areaR05LRRRRL p w left
  · exact areaR05LRRRRR p w right

theorem areaR05LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRR 2 hit with left | right
  · exact areaR05LRRRL p w left
  · exact areaR05LRRRR p w right

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRR 1 hit with left | right
  · exact areaR05LRRL p w left
  · exact areaR05LRRR p w right

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(17685594380071100,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]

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

theorem source_R05 : stationaryView.lookup (262,129,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLLLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLLLL : EfficientHigh.check ruleR06LLLLL boxR06LLLLL = true := by decide +kernel

theorem areaR06LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLL boxR06LLLLL).symm.trans geometryR06LLLLL) hit

def boxR06LLLLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR06LLLLR : EfficientHigh.check ruleR06LLLLR boxR06LLLLR = true := by decide +kernel

theorem areaR06LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLLR boxR06LLLLR).symm.trans geometryR06LLLLR) hit

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLL 2 hit with left | right
  · exact areaR06LLLLL p w left
  · exact areaR06LLLLR p w right

def boxR06LLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLLRL : EfficientHigh.check ruleR06LLLRL boxR06LLLRL = true := by decide +kernel

theorem areaR06LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRL boxR06LLLRL).symm.trans geometryR06LLLRL) hit

def boxR06LLLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR06LLLRR : EfficientHigh.check ruleR06LLLRR boxR06LLLRR = true := by decide +kernel

theorem areaR06LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRR boxR06LLLRR).symm.trans geometryR06LLLRR) hit

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLR 2 hit with left | right
  · exact areaR06LLLRL p w left
  · exact areaR06LLLRR p w right

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 1 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLRLL : EfficientHigh.check ruleR06LLRLL boxR06LLRLL = true := by decide +kernel

theorem areaR06LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRLL boxR06LLRLL).symm.trans geometryR06LLRLL) hit

def boxR06LLRLR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)

theorem geometryR06LLRLR : EfficientHigh.check ruleR06LLRLR boxR06LLRLR = true := by decide +kernel

theorem areaR06LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRLR boxR06LLRLR).symm.trans geometryR06LLRLR) hit

theorem areaR06LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLRL 2 hit with left | right
  · exact areaR06LLRLL p w left
  · exact areaR06LLRLR p w right

def boxR06LLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLRRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLRRL : EfficientHigh.check ruleR06LLRRL boxR06LLRRL = true := by decide +kernel

theorem areaR06LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRRL boxR06LLRRL).symm.trans geometryR06LLRRL) hit

def boxR06LLRRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LLRRRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done)

theorem geometryR06LLRRRL : EfficientHigh.check ruleR06LLRRRL boxR06LLRRRL = true := by decide +kernel

theorem areaR06LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRRRL boxR06LLRRRL).symm.trans geometryR06LLRRRL) hit

def boxR06LLRRRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LLRRRR : EfficientHigh.check ruleR06LLRRRR boxR06LLRRRR = true := by decide +kernel

theorem areaR06LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRRRR boxR06LLRRRR).symm.trans geometryR06LLRRRR) hit

theorem areaR06LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLRRR 3 hit with left | right
  · exact areaR06LLRRRL p w left
  · exact areaR06LLRRRR p w right

theorem areaR06LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLRR 2 hit with left | right
  · exact areaR06LLRRL p w left
  · exact areaR06LLRRR p w right

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLR 1 hit with left | right
  · exact areaR06LLRL p w left
  · exact areaR06LLRR p w right

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LRLL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR06LRLL : EfficientHigh.check ruleR06LRLL boxR06LRLL = true := by decide +kernel

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLL boxR06LRLL).symm.trans geometryR06LRLL) hit

def boxR06LRLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LRLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LRLRL : EfficientHigh.check ruleR06LRLRL boxR06LRLRL = true := by decide +kernel

theorem areaR06LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRL boxR06LRLRL).symm.trans geometryR06LRLRL) hit

def boxR06LRLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR06LRLRR : EfficientHigh.check ruleR06LRLRR boxR06LRLRR = true := by decide +kernel

theorem areaR06LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRR boxR06LRLRR).symm.trans geometryR06LRLRR) hit

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLR 2 hit with left | right
  · exact areaR06LRLRL p w left
  · exact areaR06LRLRR p w right

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 1 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LRRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR06LRRL : EfficientHigh.check ruleR06LRRL boxR06LRRL = true := by decide +kernel

theorem areaR06LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRL boxR06LRRL).symm.trans geometryR06LRRL) hit

def boxR06LRRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06LRRRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LRRRL : EfficientHigh.check ruleR06LRRRL boxR06LRRRL = true := by decide +kernel

theorem areaR06LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRL boxR06LRRRL).symm.trans geometryR06LRRRL) hit

def boxR06LRRRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR06LRRRR : EfficientHigh.check ruleR06LRRRR boxR06LRRRR = true := by decide +kernel

theorem areaR06LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRR boxR06LRRRR).symm.trans geometryR06LRRRR) hit

theorem areaR06LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRR 2 hit with left | right
  · exact areaR06LRRRL p w left
  · exact areaR06LRRRR p w right

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRR 1 hit with left | right
  · exact areaR06LRRL p w left
  · exact areaR06LRRR p w right

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(17685594380071100,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (262,129,10,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-10878787173485114,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-10878787173485114,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-538180155470775,0),(-10878787173485114,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LRL : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-10878787173485114,-8159090380113836),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit

def boxR07LRR : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-538180155470775,0),(-8159090380113836,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-10878787173485114,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (262,132,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147001726571539),(-5439393586742557,0),(0,2893530334668227)]

def boxR08L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147001726571539),(-5439393586742557,-2719696793371279),(0,2893530334668227)]

def boxR08LL : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147001726571539),(-5439393586742557,-2719696793371279),(0,2893530334668227)]

def boxR08LLL : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2073500863285769),(-5439393586742557,-2719696793371279),(0,2893530334668227)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(2073500863285769,4147001726571539),(-5439393586742557,-2719696793371279),(0,2893530334668227)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(17096074567402063,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147001726571539),(-5439393586742557,-2719696793371279),(0,2893530334668227)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147001726571539),(-2719696793371279,0),(0,2893530334668227)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨53707966263203840,[2, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨18349627774724096,[0, 2, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (262,139,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,0),(0,2782807356245487)]

def boxR09L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def boxR09LL : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def boxR09LLL : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit

def boxR09LLR : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def boxR09LLRL : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(0,1892517046932437),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def ruleR09LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLRL : EfficientHigh.check ruleR09LLRL boxR09LLRL = true := by decide +kernel

theorem areaR09LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRL boxR09LLRL).symm.trans geometryR09LLRL) hit

def boxR09LLRR : Box := [(16506554754733027,17096074567402063),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(1892517046932437,3785034093864875),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def ruleR09LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LLRR : EfficientHigh.check ruleR09LLRR boxR09LLRR = true := by decide +kernel

theorem areaR09LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRR boxR09LLRR).symm.trans geometryR09LLRR) hit

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLR 6 hit with left | right
  · exact areaR09LLRL p w left
  · exact areaR09LLRR p w right

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(17096074567402063,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,-2719696793371279),(0,2782807356245487)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-2719696793371279,0),(0,2782807356245487)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (262,139,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147005329451241),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147005329451241),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147005329451241),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (262,139,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785036976168637),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (262,139,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-15920392576948812,-10878787173485114),(594097569020146,4305441243766194),(-5439393586742557,0),(0,2856189368861832)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (262,140,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-16012335184637447,-10878787173485114),(635403143650508,4305441243766194),(-5439393586742557,0),(0,3062687698400084)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (262,140,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,3943091705811130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,3943091705811130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,3943091705811130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,3943091705811130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,3943091705811130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (262,158,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3445373330544533),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3445373330544533),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR15LL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3445373330544533),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3445373330544533),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,3445373330544533),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (262,158,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0262B000
