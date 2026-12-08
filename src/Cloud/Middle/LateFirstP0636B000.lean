import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0636B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(0,5439393586742556),(-3670133936715757,0)]
def boxR00L : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(0,5439393586742556),(-3670133936715757,0)]
def boxR00LL : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(0,2719696793371278),(-3670133936715757,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 1, 5, 4, 6]⟩,(.cut 3 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))
def boxR00LR : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,0)]
def boxR00LRL : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(3767261088295419,4036351166030806),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,0)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,0)]
def boxR00LRRL : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,-1835066968357879)]
def ruleR00LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00LRRR : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def boxR00LRRRL : Box := [(2358079250676146,2947599063345182),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def boxR00LRRRLL : Box := [(2358079250676146,2947599063345182),(254672559073023850,258209677949038070),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def ruleR00LRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 1, 5, 4, 6]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR00LRRRLR : Box := [(2358079250676146,2947599063345182),(258209677949038070,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def ruleR00LRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR00LRRRR : Box := [(2947599063345182,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14618370264370620),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def ruleR00LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(0,5439393586742556),(-3670133936715757,0)]
def boxR00RL : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(0,2719696793371278),(-3670133936715757,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 1, 5, 4, 6]⟩,(.cut 3 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) (.branch (0,1) .done .done) .done)) .done))
def boxR00RR : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,0)]
def boxR00RRL : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(3767261088295419,4036351166030806),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,0)]
def boxR00RRRL : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-3670133936715757,-1835066968357879)]
def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00RRRR : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def boxR00RRRRL : Box := [(2358079250676146,2947599063345182),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def ruleR00RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR00RRRRR : Box := [(2947599063345182,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14618370264370620,14958332363542030),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(6400329881826331,8610882487532388),(2719696793371278,5439393586742556),(-1835066968357879,0)]
def ruleR00RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(8159090380113834,10424620408055040),(6691968582176036,8610882487532388),(0,5439393586742556),(-3026911102960253,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 1, 5, 4, 6]⟩,(.cut 3 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))
def boxR02 : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(14278408165199210,14958332363542030),(3767261088295419,4305441243766194),(5439393586742556,8159090380113834),(6496785456629561,8610882487532388),(0,5439393586742556),(-3885075254547433,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(2358079250676146,3537118876014219),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,14278408165199210),(3767261088295419,4305441243766194),(5439393586742556,8159090380113834),(6415946203606230,8610882487532388),(0,5439393586742556),(-3903744656586719,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 3, 1, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(0,1179039625338073),(254672559073023850,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8496905388162896),(10878787173485113,13598483966856391),(8610882487532388,11589851511451387),(5439393586742556,5779355685913965),(-1076360310941549,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 5, 4, 6]⟩,(.cut 3 8 true (.side 10 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRRL,boxR00LRRL),(ruleR00LRRRLL,boxR00LRRRLL),(ruleR00LRRRLR,boxR00LRRRLR),(ruleR00LRRRR,boxR00LRRRR),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR00RRRL,boxR00RRRL),(ruleR00RRRRL,boxR00RRRRL),(ruleR00RRRRR,boxR00RRRRR),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((636,124,0,0),boxR00),((636,124,1,0),boxR01),((636,124,2,0),boxR02),((636,124,3,0),boxR03),((636,677,0,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 636 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 636 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit
theorem geometryR00LRRL : EfficientHigh.check ruleR00LRRL boxR00LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRL boxR00LRRL).symm.trans geometryR00LRRL) hit
theorem geometryR00LRRRLL : EfficientHigh.check ruleR00LRRRLL boxR00LRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLL boxR00LRRRLL).symm.trans geometryR00LRRRLL) hit
theorem geometryR00LRRRLR : EfficientHigh.check ruleR00LRRRLR boxR00LRRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRLR boxR00LRRRLR).symm.trans geometryR00LRRRLR) hit
theorem areaR00LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRRL 1 hit with left | right
  · exact areaR00LRRRLL p w left
  · exact areaR00LRRRLR p w right
theorem geometryR00LRRRR : EfficientHigh.check ruleR00LRRRR boxR00LRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRRRR boxR00LRRRR).symm.trans geometryR00LRRRR) hit
theorem areaR00LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRRR 0 hit with left | right
  · exact areaR00LRRRL p w left
  · exact areaR00LRRRR p w right
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRR 8 hit with left | right
  · exact areaR00LRRL p w left
  · exact areaR00LRRR p w right
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit
theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit
theorem geometryR00RRRRL : EfficientHigh.check ruleR00RRRRL boxR00RRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR00RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRL boxR00RRRRL).symm.trans geometryR00RRRRL) hit
theorem geometryR00RRRRR : EfficientHigh.check ruleR00RRRRR boxR00RRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR00RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRRR boxR00RRRRR).symm.trans geometryR00RRRRR) hit
theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRR 0 hit with left | right
  · exact areaR00RRRRL p w left
  · exact areaR00RRRRR p w right
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 8 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (636,124,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (636,124,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (636,124,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (636,124,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (636,677,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0636B000
