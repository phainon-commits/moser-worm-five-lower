import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0260B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(16506554754733027,17096074567402063),(134410517288540364,137947636164554584),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR00LL : Box := [(16506554754733027,17096074567402063),(134410517288540364,137947636164554584),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(16506554754733027,17096074567402063),(134410517288540364,137947636164554584),(24759832132099540,28296951008113761),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 7, 12]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(16506554754733027,17096074567402063),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : tailAdaptiveView.lookup (260,268,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR01LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR01RL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR01RLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : tailAdaptiveView.lookup (260,268,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,0)]

def boxR02L : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,0)]

def boxR02LL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-807270233206162),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,0)]

def boxR02LLL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-807270233206162),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,-1878451044288264)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-807270233206162),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-1878451044288264,0)]

def boxR02LLRL : Box := [(16506554754733027,17096074567402063),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-807270233206162),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-1878451044288264,0)]

def ruleR02LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLRL : EfficientHigh.check ruleR02LLRL boxR02LLRL = true := by decide +kernel

theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRL boxR02LLRL).symm.trans geometryR02LLRL) hit

def boxR02LLRR : Box := [(16506554754733027,17096074567402063),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-807270233206162),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-1878451044288264,0)]

def ruleR02LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02LLRR : EfficientHigh.check ruleR02LLRR boxR02LLRR = true := by decide +kernel

theorem areaR02LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRR boxR02LLRR).symm.trans geometryR02LLRR) hit

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLR 1 hit with left | right
  · exact areaR02LLRL p w left
  · exact areaR02LLRR p w right

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-807270233206162,-538180155470775),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(17096074567402063,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-16318180760227671,-13598483966856393),(0,1832921093207429),(-8159090380113836,-5439393586742557),(-3756902088576528,0)]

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

theorem source_R02 : stationaryView.lookup (260,306,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03LLLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := by decide +kernel

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit

def boxR03LLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03LLLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LLLRL : EfficientHigh.check ruleR03LLLRL boxR03LLLRL = true := by decide +kernel

theorem areaR03LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLRL boxR03LLLRL).symm.trans geometryR03LLLRL) hit

def boxR03LLLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LLLRR : EfficientHigh.check ruleR03LLLRR boxR03LLLRR = true := by decide +kernel

theorem areaR03LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLRR boxR03LLLRR).symm.trans geometryR03LLLRR) hit

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLR 8 hit with left | right
  · exact areaR03LLLRL p w left
  · exact areaR03LLLRR p w right

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 3 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]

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

theorem source_R03 : stationaryView.lookup (260,306,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-7971630027208375,-4305441243766195)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit

def boxR04LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04LLRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def ruleR04LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLRL : EfficientHigh.check ruleR04LLRL boxR04LLRL = true := by decide +kernel

theorem areaR04LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRL boxR04LLRL).symm.trans geometryR04LLRL) hit

def boxR04LLRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04LLRRL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04LLRRLL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def boxR04LLRRLLL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-6138535635487285)]

def ruleR04LLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLRRLLL : EfficientHigh.check ruleR04LLRRLLL boxR04LLRRLLL = true := by decide +kernel

theorem areaR04LLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRLLL boxR04LLRRLLL).symm.trans geometryR04LLRRLLL) hit

def boxR04LLRRLLR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-6138535635487285,-4305441243766195)]

def ruleR04LLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 0]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR04LLRRLLR : EfficientHigh.check ruleR04LLRRLLR boxR04LLRRLLR = true := by decide +kernel

theorem areaR04LLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRLLR boxR04LLRRLLR).symm.trans geometryR04LLRRLLR) hit

theorem areaR04LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLRRLL 8 hit with left | right
  · exact areaR04LLRRLLL p w left
  · exact areaR04LLRRLLR p w right

def boxR04LLRRLR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def ruleR04LLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)) .done))

theorem geometryR04LLRRLR : EfficientHigh.check ruleR04LLRRLR boxR04LLRRLR = true := by decide +kernel

theorem areaR04LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRLR boxR04LLRRLR).symm.trans geometryR04LLRRLR) hit

theorem areaR04LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLRRL 4 hit with left | right
  · exact areaR04LLRRLL p w left
  · exact areaR04LLRRLR p w right

def boxR04LLRRR : Box := [(17096074567402063,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-8159090380113836,-5439393586742557),(-7971630027208375,-4305441243766195)]

def ruleR04LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LLRRR : EfficientHigh.check ruleR04LLRRR boxR04LLRRR = true := by decide +kernel

theorem areaR04LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLRRR boxR04LLRRR).symm.trans geometryR04LLRRR) hit

theorem areaR04LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLRR 0 hit with left | right
  · exact areaR04LLRRL p w left
  · exact areaR04LLRRR p w right

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLR 3 hit with left | right
  · exact areaR04LLRL p w left
  · exact areaR04LLRR p w right

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-7971630027208375,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-7971630027208375,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (260,306,10,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7148983784298430,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨10181316164983040,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨61876277872944896,[0, 2, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (260,306,13,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7690787716173372,-4305441243766195)]

def boxR06L : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7690787716173372,-4305441243766195)]

def boxR06LL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7690787716173372,-4305441243766195)]

def boxR06LLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LLLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def ruleR06LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LLLL : EfficientHigh.check ruleR06LLLL boxR06LLLL = true := by decide +kernel

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLL boxR06LLLL).symm.trans geometryR06LLLL) hit

def boxR06LLLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LLLRL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LLLRLL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LLLRLLL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-5998114479969784)]

def ruleR06LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LLLRLLL : EfficientHigh.check ruleR06LLLRLLL boxR06LLLRLLL = true := by decide +kernel

theorem areaR06LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRLLL boxR06LLLRLLL).symm.trans geometryR06LLLRLLL) hit

def boxR06LLLRLLR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-807270233206162),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-5998114479969784,-4305441243766195)]

def ruleR06LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR06LLLRLLR : EfficientHigh.check ruleR06LLLRLLR boxR06LLLRLLR = true := by decide +kernel

theorem areaR06LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRLLR boxR06LLLRLLR).symm.trans geometryR06LLLRLLR) hit

theorem areaR06LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLRLL 8 hit with left | right
  · exact areaR06LLLRLLL p w left
  · exact areaR06LLLRLLR p w right

def boxR06LLLRLR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LLLRLRL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-5998114479969784)]

def ruleR06LLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LLLRLRL : EfficientHigh.check ruleR06LLLRLRL boxR06LLLRLRL = true := by decide +kernel

theorem areaR06LLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRLRL boxR06LLLRLRL).symm.trans geometryR06LLLRLRL) hit

def boxR06LLLRLRR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-807270233206162,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-5998114479969784,-4305441243766195)]

def ruleR06LLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LLLRLRR : EfficientHigh.check ruleR06LLLRLRR boxR06LLLRLRR = true := by decide +kernel

theorem areaR06LLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRLRR boxR06LLLRLRR).symm.trans geometryR06LLLRLRR) hit

theorem areaR06LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLRLR 8 hit with left | right
  · exact areaR06LLLRLRL p w left
  · exact areaR06LLLRLRR p w right

theorem areaR06LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLRL 4 hit with left | right
  · exact areaR06LLLRLL p w left
  · exact areaR06LLLRLR p w right

def boxR06LLLRR : Box := [(17096074567402063,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def ruleR06LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLLRR : EfficientHigh.check ruleR06LLLRR boxR06LLLRR = true := by decide +kernel

theorem areaR06LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLRR boxR06LLLRR).symm.trans geometryR06LLLRR) hit

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLLR 0 hit with left | right
  · exact areaR06LLLRL p w left
  · exact areaR06LLLRR p w right

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 3 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(-7690787716173372,-4305441243766195)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7690787716173372,-4305441243766195)]

def boxR06LRL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LRLL : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def ruleR06LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLL : EfficientHigh.check ruleR06LRLL boxR06LRLL = true := by decide +kernel

theorem areaR06LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLL boxR06LRLL).symm.trans geometryR06LRLL) hit

def boxR06LRLR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LRLRL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def boxR06LRLRLL : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-5998114479969784)]

def ruleR06LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRLL : EfficientHigh.check ruleR06LRLRLL boxR06LRLRLL = true := by decide +kernel

theorem areaR06LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRLL boxR06LRLRLL).symm.trans geometryR06LRLRLL) hit

def boxR06LRLRLR : Box := [(16506554754733027,17096074567402063),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-5998114479969784,-4305441243766195)]

def ruleR06LRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRLR : EfficientHigh.check ruleR06LRLRLR boxR06LRLRLR = true := by decide +kernel

theorem areaR06LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRLR boxR06LRLRLR).symm.trans geometryR06LRLRLR) hit

theorem areaR06LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLRL 8 hit with left | right
  · exact areaR06LRLRLL p w left
  · exact areaR06LRLRLR p w right

def boxR06LRLRR : Box := [(17096074567402063,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-7690787716173372,-4305441243766195)]

def ruleR06LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRLRR : EfficientHigh.check ruleR06LRLRR boxR06LRLRR = true := by decide +kernel

theorem areaR06LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRLRR boxR06LRLRR).symm.trans geometryR06LRLRR) hit

theorem areaR06LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRLR 0 hit with left | right
  · exact areaR06LRLRL p w left
  · exact areaR06LRLRR p w right

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRL 3 hit with left | right
  · exact areaR06LRLL p w left
  · exact areaR06LRLR p w right

def boxR06LRR : Box := [(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(-7690787716173372,-4305441243766195)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(17685594380071100,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-7690787716173372,-4305441243766195)]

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

theorem source_R06 : stationaryView.lookup (260,306,15,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(104787594401835,2152720621883097),(-5439393586742557,-2719696793371279),(-8051887775447819,-4305441243766195)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (260,333,2,0) = some boxR07 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0260B000
