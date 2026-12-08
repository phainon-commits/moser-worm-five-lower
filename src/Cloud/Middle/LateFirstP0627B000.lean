import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0627B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,538180155470774)]
def boxR00L : Box := [(69563337894946331,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,269090077735387)]
def boxR00LL : Box := [(69563337894946331,70152857707615368),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,269090077735387)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨52209684615627776,[1, 11, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨18178027377033216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1669882045266944,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR00LR : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,269090077735387)]
def boxR00LRL : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,12379916066049770),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,269090077735387)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨52209684615627776,[1, 11, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨18178027377033216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1669882045266944,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(0,269090077735387)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(69563337894946331,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12063076789928552,-8610882487532389),(2719696793371278,5439393586742556),(269090077735387,538180155470774)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨52209684615627776,[1, 11, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨18178027377033216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1669882045266944,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done
def boxR01 : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,538180155470774)]
def boxR01L : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def boxR01LL : Box := [(68384298269608258,69563337894946331),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨52697508106674688,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17523065419091200,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1837020512162048,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01LR : Box := [(69563337894946331,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def boxR01LRL : Box := [(69563337894946331,70152857707615368),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨52697508106674688,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17523065419091200,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1837020512162048,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def boxR01LRRL : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10798535550141163),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR01LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)
def boxR01LRRR : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-10798535550141163,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def boxR01LRRRL : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-10798535550141163,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR01LRRRL : FullHigh.Rule := .corner [⟨⟨52697508106674688,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17523065419091200,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1837020512162048,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01LRRRR : Box := [(70152857707615368,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-10798535550141163,-8680747368983742),(5439393586742556,6799241983428195),(0,269090077735387)]
def ruleR01LRRRR : FullHigh.Rule := .corner [⟨⟨47425331716630272,[1, 11, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨17071696169598464,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨5084539561392128,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2476026590307072,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done
def boxR01R : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8534362366695692,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8680747368983742),(5439393586742556,6799241983428195),(269090077735387,538180155470774)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨52697508106674688,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17523065419091200,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1837020512162048,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-5536061731448199,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6759618413186664),(5439393586742556,6799241983428195),(0,2152720621883097)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6468727670663073,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5717996347754860),(5439393586742556,6799241983428195),(0,2152720621883097)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRRL,boxR01LRRL),(ruleR01LRRRL,boxR01LRRRL),(ruleR01LRRRR,boxR01LRRRR),(ruleR01R,boxR01R),(ruleR02,boxR02),(ruleR03,boxR03)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((627,392,0,0),boxR00),((627,477,0,0),boxR01),((627,477,2,0),boxR02),((627,477,3,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 627 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 627 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (627,392,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRRL : EfficientHigh.check ruleR01LRRL boxR01LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRL boxR01LRRL).symm.trans geometryR01LRRL) hit
theorem geometryR01LRRRL : EfficientHigh.check ruleR01LRRRL boxR01LRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRRL boxR01LRRRL).symm.trans geometryR01LRRRL) hit
theorem geometryR01LRRRR : EfficientHigh.check ruleR01LRRRR boxR01LRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRRR boxR01LRRRR).symm.trans geometryR01LRRRR) hit
theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRRR 2 hit with left | right
  · exact areaR01LRRRL p w left
  · exact areaR01LRRRR p w right
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LRR 6 hit with left | right
  · exact areaR01LRRL p w left
  · exact areaR01LRRR p w right
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 0 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (627,477,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (627,477,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (627,477,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0627B000
