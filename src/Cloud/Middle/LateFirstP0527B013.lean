import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR00L : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def boxR00LL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def boxR00LLL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def boxR00LLLL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def ruleR00LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 9]⟩,.terminal⟩] .done

theorem geometryR00LLLL : EfficientHigh.check ruleR00LLLL boxR00LLLL = true := by decide +kernel

theorem areaR00LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLL boxR00LLLL).symm.trans geometryR00LLLL) hit

def boxR00LLLR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def ruleR00LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LLLR : EfficientHigh.check ruleR00LLLR boxR00LLLR = true := by decide +kernel

theorem areaR00LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLR boxR00LLLR).symm.trans geometryR00LLLR) hit

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLL 4 hit with left | right
  · exact areaR00LLLL p w left
  · exact areaR00LLLR p w right

def boxR00LLR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(15032755223060435,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨15193504468229888,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨44839694682357504,[12, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12024394887340544,[9, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(538180155470774,1076360310941548)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨15193504468229888,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨44839694682357504,[12, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12024394887340544,[9, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(15917034942063990,17685594380071100),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨15193504468229888,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨44839694682357504,[12, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12024394887340544,[9, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (527,4466,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(5169861435667746,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12822329643907689),(-8159090380113836,-6799241983428197),(0,1076360310941548)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (527,4466,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def boxR02LL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def boxR02LLL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def boxR02LLLL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def boxR02LLLRL : Box := [(14148475504056880,15327515129394953),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def boxR02LLLRLL : Box := [(14148475504056880,15327515129394953),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def boxR02LLLRLLL : Box := [(14148475504056880,15327515129394953),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def ruleR02LLLRLLL : FullHigh.Rule := .corner [⟨⟨47297331956898560,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369748177958144,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15390513903071232,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LLLRLLL : EfficientHigh.check ruleR02LLLRLLL boxR02LLLRLLL = true := by decide +kernel

theorem areaR02LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRLLL boxR02LLLRLLL).symm.trans geometryR02LLLRLLL) hit

def boxR02LLLRLLR : Box := [(14148475504056880,15327515129394953),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,538180155470774)]

def ruleR02LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLLRLLR : EfficientHigh.check ruleR02LLLRLLR boxR02LLLRLLR = true := by decide +kernel

theorem areaR02LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRLLR boxR02LLLRLLR).symm.trans geometryR02LLLRLLR) hit

theorem areaR02LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRLL 4 hit with left | right
  · exact areaR02LLLRLLL p w left
  · exact areaR02LLLRLLR p w right

def boxR02LLLRLR : Box := [(14148475504056880,15327515129394953),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,538180155470774)]

def ruleR02LLLRLR : FullHigh.Rule := .corner [⟨⟨47297331956898560,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369748177958144,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15390513903071232,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LLLRLR : EfficientHigh.check ruleR02LLLRLR boxR02LLLRLR = true := by decide +kernel

theorem areaR02LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRLR boxR02LLLRLR).symm.trans geometryR02LLLRLR) hit

theorem areaR02LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRL 7 hit with left | right
  · exact areaR02LLLRLL p w left
  · exact areaR02LLLRLR p w right

def boxR02LLLRR : Box := [(15327515129394953,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15032755223060435),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def ruleR02LLLRR : FullHigh.Rule := .corner [⟨⟨47297331956898560,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369748177958144,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15390513903071232,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LLLRR : EfficientHigh.check ruleR02LLLRR boxR02LLLRR = true := by decide +kernel

theorem areaR02LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRR boxR02LLLRR).symm.trans geometryR02LLLRR) hit

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLR 0 hit with left | right
  · exact areaR02LLLRL p w left
  · exact areaR02LLLRR p w right

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 5 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(15032755223060435,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,538180155470774)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨47297331956898560,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369748177958144,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15390513903071232,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(14148475504056880,15917034942063990),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(538180155470774,1076360310941548)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨47297331956898560,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369748177958144,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15390513903071232,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(15917034942063990,17685594380071100),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,1076360310941548)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨47297331956898560,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9369748177958144,[9, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨15390513903071232,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (527,4468,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,11300782384905073),(-8159090380113836,-5439393586742557),(9532361485272874,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (527,4736,20,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,11300748517835876),(-8159090380113836,-5439393586742557),(9532468851087990,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (527,4736,21,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,10920716766879844),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (527,4736,24,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10792132872622923),(-5439393586742557,-2719696793371279),(9117793250070403,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (527,4736,25,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-4079545190056918),(664007846755744,2152720621883097)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-4759469388399738),(664007846755744,2152720621883097)]

def boxR07LL : Box := [(11790396253380733,12969435878718806),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-4759469388399738),(664007846755744,2152720621883097)]

def boxR07LLL : Box := [(11790396253380733,12969435878718806),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-5099431487571148),(664007846755744,2152720621883097)]

def boxR07LLLL : Box := [(11790396253380733,12969435878718806),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-5099431487571148),(664007846755744,2152720621883097)]

def ruleR07LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 5, 4, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07LLLL : EfficientHigh.check ruleR07LLLL boxR07LLLL = true := by decide +kernel

theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLL boxR07LLLL).symm.trans geometryR07LLLL) hit

def boxR07LLLR : Box := [(11790396253380733,12969435878718806),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-5099431487571148),(664007846755744,2152720621883097)]

def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 8, 5, 4, 0]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := by decide +kernel

theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 1 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right

def boxR07LLR : Box := [(11790396253380733,12969435878718806),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5099431487571148,-4759469388399738),(664007846755744,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(12969435878718806,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-5439393586742557,-4759469388399738),(664007846755744,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,14710720673005514),(-4759469388399738,-4079545190056918),(664007846755744,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (527,4954,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(9150890023587964,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 1, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (527,4961,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10130402766414716,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (527,4973,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(14148475504056880,16506554754733027),(297117985585194491,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RLL : Box := [(14148475504056880,16506554754733027),(297117985585194491,311266461089251372),(10611356628042660,12379916066049770),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(14148475504056880,16506554754733027),(297117985585194491,311266461089251372),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10RLRL : Box := [(14148475504056880,16506554754733027),(297117985585194491,311266461089251372),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12569748681542331),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(14148475504056880,16506554754733027),(297117985585194491,311266461089251372),(12379916066049770,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(12569748681542331,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLRR : EfficientHigh.check ruleR10RLRR boxR10RLRR = true := by decide +kernel

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRR boxR10RLRR).symm.trans geometryR10RLRR) hit

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 6 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(16506554754733027,18864634005409174),(297117985585194491,311266461089251372),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(1885991511216362,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16528614875552274),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal (.cut 3 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (527,5013,10,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12378143575827807),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-4079545190056918,-2719696793371279),(1883630544147709,2152720621883097)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12109053498092420),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-4079545190056918,-2719696793371279),(1883630544147709,2152720621883097)]

def boxR11LL : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12109053498092420),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-4079545190056918,-3399620991714099),(1883630544147709,2152720621883097)]

def boxR11LLL : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12109053498092420),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-4079545190056918,-3739583090885509),(1883630544147709,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨69915943700846336,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨2141650337081600,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12109053498092420),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-3739583090885509,-3399620991714099),(1883630544147709,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11839963420357033,12109053498092420),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-3399620991714099,-2719696793371279),(1883630544147709,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨50491461383776768,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨1213767634551552,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨20352365019599616,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(12109053498092420,12378143575827807),(-19037877553598949,-16318180760227671),(12916323731298582,16282720497625666),(-4079545190056918,-2719696793371279),(1883630544147709,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨50491461383776768,[0, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨1213767634551552,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨20352365019599616,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (527,5042,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-15823654536376954,-10878787173485114),(10776930161432800,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (527,5042,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-10878787173485114),(10001643051628343,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (527,5042,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-14205578924401130,-10878787173485114),(11356370495249692,12916323731298582),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (527,5042,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(9250463530485215,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (527,5043,8,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B013
