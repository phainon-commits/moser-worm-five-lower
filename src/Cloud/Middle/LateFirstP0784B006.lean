import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0784B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,5439393586742556),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-13598483966856393),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-8610882487532389,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-8610882487532389,0)]

def boxR00LRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-8610882487532389,0)]

def boxR00LRLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := by decide +kernel

theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit

def boxR00LRLR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00LRLR : FullHigh.Rule := .corner [⟨⟨3739906759679232,[2, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨67292622188123648,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨1025065090125056,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00LRLR : EfficientHigh.check ruleR00LRLR boxR00LRLR = true := by decide +kernel

theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLR boxR00LRLR).symm.trans geometryR00LRLR) hit

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 8 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right

def boxR00LRR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(15917034942063990,17685594380071100),(-13598483966856393,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(0,2719696793371278),(-8610882487532389,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-17055409931165055,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-735078251755352),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (784,12725,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-13598483966856393),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LRL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LRLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR01LRLL : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01LRLL : EfficientHigh.check ruleR01LRLL boxR01LRLL = true := by decide +kernel

theorem areaR01LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRLL boxR01LRLL).symm.trans geometryR01LRLL) hit

def boxR01LRLR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01LRLR : FullHigh.Rule := .corner [⟨⟨5714066402351360,[2, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨65763838232386816,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨579689403189760,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LRLR : EfficientHigh.check ruleR01LRLR boxR01LRLR = true := by decide +kernel

theorem areaR01LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRLR boxR01LRLR).symm.trans geometryR01LRLR) hit

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRL 8 hit with left | right
  · exact areaR01LRLL p w left
  · exact areaR01LRLR p w right

def boxR01LRR : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(15917034942063990,17685594380071100),(-13598483966856393,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-16947942514840949,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-73093061664252),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (784,12725,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-668344993340887),(0,5439393586742556),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-668344993340887),(0,2719696793371278),(-8610882487532389,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨69516832485953024,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2540761551974912,[2, 10, 11, 8, 5, 0]⟩,.terminal⟩] (.branch (0,0) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done) .done)))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-668344993340887),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨69437803017385216,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2619791020542720,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (784,12725,8,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-16318180760227671,-10878787173485114),(-14683752397860879,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1524708425653059),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (784,12725,9,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-13598483966856393),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR04RLRL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR04RLRLL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,19454153818078210),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR04RLRLLL : Box := [(61310060517579817,63668139768255964),(353711887601422013,367860363105478894),(17685594380071100,19454153818078210),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR04RLRLLL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RLRLLL : EfficientHigh.check ruleR04RLRLLL boxR04RLRLLL = true := by decide +kernel

theorem areaR04RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLL boxR04RLRLLL).symm.trans geometryR04RLRLLL) hit

def boxR04RLRLLR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,19454153818078210),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR04RLRLLRL : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,19454153818078210),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-8610882487532389,0)]

def ruleR04RLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))

theorem geometryR04RLRLLRL : EfficientHigh.check ruleR04RLRLLRL boxR04RLRLLRL = true := by decide +kernel

theorem areaR04RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLRL boxR04RLRLLRL).symm.trans geometryR04RLRLLRL) hit

def boxR04RLRLLRR : Box := [(63668139768255964,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,19454153818078210),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,0)]

def ruleR04RLRLLRR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RLRLLRR : EfficientHigh.check ruleR04RLRLLRR boxR04RLRLLRR = true := by decide +kernel

theorem areaR04RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLRR boxR04RLRLLRR).symm.trans geometryR04RLRLLRR) hit

theorem areaR04RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLLR 7 hit with left | right
  · exact areaR04RLRLLRL p w left
  · exact areaR04RLRLLRR p w right

theorem areaR04RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLL 0 hit with left | right
  · exact areaR04RLRLLL p w left
  · exact areaR04RLRLLR p w right

def boxR04RLRLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(19454153818078210,21222713256085320),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR04RLRLR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RLRLR : EfficientHigh.check ruleR04RLRLR boxR04RLRLR = true := by decide +kernel

theorem areaR04RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLR boxR04RLRLR).symm.trans geometryR04RLRLR) hit

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRL 2 hit with left | right
  · exact areaR04RLRLL p w left
  · exact areaR04RLRLR p w right

def boxR04RLRR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 6 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-15400125939355867,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (784,12729,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-792327289642546),(-21757574346970227,-16318180760227671),(-16553880429749792,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (784,12729,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-783335222482553),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (784,12729,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (784,12729,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (784,12729,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (784,12729,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (784,12729,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨67627104869033984,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2243358523091456,[0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨2187130645802496,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (784,12729,8,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-16754850500673454,-8610882487532389),(-5439393586742557,0),(-16189023287522208,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨67627104869033984,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2243358523091456,[0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨2187130645802496,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (784,12729,9,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨67627104869033984,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2243358523091456,[0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨2187130645802496,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (784,12729,10,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨67627104869033984,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2243358523091456,[0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨2187130645802496,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (784,12729,11,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,5439393586742556),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,5439393586742556),(-8610882487532389,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,5439393586742556),(-8610882487532389,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,2719696793371278),(-8610882487532389,0)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-13598483966856393),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,2719696793371278),(-8610882487532389,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,2719696793371278),(-8610882487532389,0)]

def boxR15RLRL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR15RLRL : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR15RLRL : EfficientHigh.check ruleR15RLRL boxR15RLRL = true := by decide +kernel

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRL boxR15RLRL).symm.trans geometryR15RLRL) hit

def boxR15RLRR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-13598483966856393,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(0,2719696793371278),(-4305441243766195,0)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨2415035502752256,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨69642558535175680,[9, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 8 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(17685594380071100,21222713256085320),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-172760964009693),(2719696793371278,5439393586742556),(-8610882487532389,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨69635220718395392,[9, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2422373319532544,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (784,12729,12,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0784B006
