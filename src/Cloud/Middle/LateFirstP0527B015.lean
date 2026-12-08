import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-27196967933712784,-24477271140341506),(1076360310941548,1614540466412322),(-19037877553598949,-16318180760227671),(0,1239882050243700),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(0,2018097580669858),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR02 : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3229080932824645,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LL : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3229080932824645,3498171010560032),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3229080932824645,3498171010560032),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LLLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02LLLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LLLLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def boxR02LLLLRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-20397725950284588,-19037877553598949),(0,1076360310941548),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def ruleR02LLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done
def boxR02LLLLRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-20397725950284588,-19037877553598949),(1076360310941548,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def ruleR02LLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR02LLLLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3229080932824645,3498171010560032),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11]⟩,.terminal⟩] .done
def boxR02LLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-23117422743655867,-21757574346970227),(3229080932824645,3498171010560032),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02LLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3229080932824645,3498171010560032),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LRLLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02LRLLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LRLLRL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def boxR02LRLLRLL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-20397725950284588,-19037877553598949),(0,1076360310941548),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def ruleR02LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done
def boxR02LRLLRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-20397725950284588,-19037877553598949),(1076360310941548,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def ruleR02LRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02LRLLRR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 11]⟩,.terminal⟩] .done
def boxR02LRLR : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-23117422743655867,-21757574346970227),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02LRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LRRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02LRRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02LRRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3498171010560032,3767261088295419),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02LRRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-23117422743655867,-21757574346970227),(3498171010560032,3767261088295419),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02R : Box := [(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3767261088295419,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RL : Box := [(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3767261088295419,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-21757574346970227),(3767261088295419,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3767261088295419,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RRLL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3767261088295419,4305441243766194),(-21757574346970227,-20397725950284588),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1]⟩,.terminal⟩] .done
def boxR02RRLR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3767261088295419,4305441243766194),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RRLRL : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3767261088295419,4305441243766194),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]
def ruleR02RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02RRLRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-24477271140341506,-23117422743655867),(3767261088295419,4305441243766194),(-20397725950284588,-19037877553598949),(0,2152720621883097),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def boxR02RRR : Box := [(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-23117422743655867,-21757574346970227),(3767261088295419,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4051191067234949)]
def boxR03L : Box := [(56593902016227524,57772941641565597),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4051191067234949)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(57772941641565597,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4051191067234949)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02LLLLL,boxR02LLLLL),(ruleR02LLLLRLL,boxR02LLLLRLL),(ruleR02LLLLRLR,boxR02LLLLRLR),(ruleR02LLLLRR,boxR02LLLLRR),(ruleR02LLLR,boxR02LLLR),(ruleR02LLR,boxR02LLR),(ruleR02LRLLL,boxR02LRLLL),(ruleR02LRLLRLL,boxR02LRLLRLL),(ruleR02LRLLRLR,boxR02LRLLRLR),(ruleR02LRLLRR,boxR02LRLLRR),(ruleR02LRLR,boxR02LRLR),(ruleR02LRRLL,boxR02LRRLL),(ruleR02LRRLR,boxR02LRRLR),(ruleR02LRRR,boxR02LRRR),(ruleR02RL,boxR02RL),(ruleR02RRLL,boxR02RRLL),(ruleR02RRLRL,boxR02RRLRL),(ruleR02RRLRR,boxR02RRLRR),(ruleR02RRR,boxR02RRR),(ruleR03L,boxR03L),(ruleR03R,boxR03R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((527,5970,1,0),boxR00),((527,5990,0,0),boxR01),((527,5998,0,0),boxR02),((527,6091,4,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 527 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 527 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (527,5970,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (527,5990,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LLLLL : EfficientHigh.check ruleR02LLLLL boxR02LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLL boxR02LLLLL).symm.trans geometryR02LLLLL) hit
theorem geometryR02LLLLRLL : EfficientHigh.check ruleR02LLLLRLL boxR02LLLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02LLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLRLL boxR02LLLLRLL).symm.trans geometryR02LLLLRLL) hit
theorem geometryR02LLLLRLR : EfficientHigh.check ruleR02LLLLRLR boxR02LLLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLRLR boxR02LLLLRLR).symm.trans geometryR02LLLLRLR) hit
theorem areaR02LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLLRL 6 hit with left | right
  · exact areaR02LLLLRLL p w left
  · exact areaR02LLLLRLR p w right
theorem geometryR02LLLLRR : EfficientHigh.check ruleR02LLLLRR boxR02LLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLLRR boxR02LLLLRR).symm.trans geometryR02LLLLRR) hit
theorem areaR02LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLLR 7 hit with left | right
  · exact areaR02LLLLRL p w left
  · exact areaR02LLLLRR p w right
theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLL 5 hit with left | right
  · exact areaR02LLLLL p w left
  · exact areaR02LLLLR p w right
theorem geometryR02LLLR : EfficientHigh.check ruleR02LLLR boxR02LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLR boxR02LLLR).symm.trans geometryR02LLLR) hit
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 3 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LRLLL : EfficientHigh.check ruleR02LRLLL boxR02LRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLL boxR02LRLLL).symm.trans geometryR02LRLLL) hit
theorem geometryR02LRLLRLL : EfficientHigh.check ruleR02LRLLRLL boxR02LRLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLRLL boxR02LRLLRLL).symm.trans geometryR02LRLLRLL) hit
theorem geometryR02LRLLRLR : EfficientHigh.check ruleR02LRLLRLR boxR02LRLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLRLR boxR02LRLLRLR).symm.trans geometryR02LRLLRLR) hit
theorem areaR02LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLLRL 6 hit with left | right
  · exact areaR02LRLLRLL p w left
  · exact areaR02LRLLRLR p w right
theorem geometryR02LRLLRR : EfficientHigh.check ruleR02LRLLRR boxR02LRLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLLRR boxR02LRLLRR).symm.trans geometryR02LRLLRR) hit
theorem areaR02LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLLR 7 hit with left | right
  · exact areaR02LRLLRL p w left
  · exact areaR02LRLLRR p w right
theorem areaR02LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRLL 5 hit with left | right
  · exact areaR02LRLLL p w left
  · exact areaR02LRLLR p w right
theorem geometryR02LRLR : EfficientHigh.check ruleR02LRLR boxR02LRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRLR boxR02LRLR).symm.trans geometryR02LRLR) hit
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRL 3 hit with left | right
  · exact areaR02LRLL p w left
  · exact areaR02LRLR p w right
theorem geometryR02LRRLL : EfficientHigh.check ruleR02LRRLL boxR02LRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR02LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLL boxR02LRRLL).symm.trans geometryR02LRRLL) hit
theorem geometryR02LRRLR : EfficientHigh.check ruleR02LRRLR boxR02LRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR02LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRLR boxR02LRRLR).symm.trans geometryR02LRRLR) hit
theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRL 5 hit with left | right
  · exact areaR02LRRLL p w left
  · exact areaR02LRRLR p w right
theorem geometryR02LRRR : EfficientHigh.check ruleR02LRRR boxR02LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRR boxR02LRRR).symm.trans geometryR02LRRR) hit
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 3 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RRLL : EfficientHigh.check ruleR02RRLL boxR02RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR02RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLL boxR02RRLL).symm.trans geometryR02RRLL) hit
theorem geometryR02RRLRL : EfficientHigh.check ruleR02RRLRL boxR02RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR02RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRL boxR02RRLRL).symm.trans geometryR02RRLRL) hit
theorem geometryR02RRLRR : EfficientHigh.check ruleR02RRLRR boxR02RRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR02RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRLRR boxR02RRLRR).symm.trans geometryR02RRLRR) hit
theorem areaR02RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRLR 7 hit with left | right
  · exact areaR02RRLRL p w left
  · exact areaR02RRLRR p w right
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRL 5 hit with left | right
  · exact areaR02RRLL p w left
  · exact areaR02RRLR p w right
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (527,5998,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (527,6091,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0527B015
