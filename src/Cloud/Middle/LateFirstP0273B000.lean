import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0273B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-16318180760227671,-10878787173485114),(-7081522023608241,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01L : Box := [(56593902016227524,57772941641565597),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLLL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLLLL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01RLLLR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLLLRL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLLLRLL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR01RLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01RLLLRLR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def boxR01RLLLRLRL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RLLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 4]⟩,.terminal⟩] .done
def boxR01RLLLRLRR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def boxR01RLLLRLRRL : Box := [(57772941641565597,58362461454234633),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RLLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RLLLRLRRR : Box := [(58362461454234633,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def boxR01RLLLRLRRRL : Box := [(58362461454234633,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-4036351166030808),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RLLLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01RLLLRLRRRR : Box := [(58362461454234633,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4036351166030808,-3767261088295421),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RLLLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RLLLRR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLLLRRL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR01RLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR01RLLLRRR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def boxR01RLLLRRRL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RLLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR01RLLLRRRR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RLLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01RLLR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RLR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RLRL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RLRR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RRL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RRLL : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))
def boxR01RRLR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(-5439393586742557,0),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RRR : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,14148475504056880),(-5439393586742557,0),(-2690900777353873,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02L : Box := [(56593902016227524,57772941641565597),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RL : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLL : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLL : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))
def boxR02RLLR : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RLR : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLRL : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RLRR : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(-5439393586742557,0),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(57772941641565597,58951981266903670),(212227132560853208,219301370312881648),(0,14148475504056880),(-5439393586742557,0),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8423547154552584,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8299172144363418,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RLLLL,boxR01RLLLL),(ruleR01RLLLRLL,boxR01RLLLRLL),(ruleR01RLLLRLRL,boxR01RLLLRLRL),(ruleR01RLLLRLRRL,boxR01RLLLRLRRL),(ruleR01RLLLRLRRRL,boxR01RLLLRLRRRL),(ruleR01RLLLRLRRRR,boxR01RLLLRLRRRR),(ruleR01RLLLRRL,boxR01RLLLRRL),(ruleR01RLLLRRRL,boxR01RLLLRRRL),(ruleR01RLLLRRRR,boxR01RLLLRRRR),(ruleR01RLLR,boxR01RLLR),(ruleR01RLRL,boxR01RLRL),(ruleR01RLRR,boxR01RLRR),(ruleR01RRLL,boxR01RRLL),(ruleR01RRLR,boxR01RRLR),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02RLLL,boxR02RLLL),(ruleR02RLLR,boxR02RLLR),(ruleR02RLRL,boxR02RLRL),(ruleR02RLRR,boxR02RLRR),(ruleR02RR,boxR02RR),(ruleR03,boxR03)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((273,80,1,0),boxR00),((273,88,3,0),boxR01),((273,88,6,0),boxR02),((273,88,7,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 273 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 273 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (273,80,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLLLL : EfficientHigh.check ruleR01RLLLL boxR01RLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLL boxR01RLLLL).symm.trans geometryR01RLLLL) hit
theorem geometryR01RLLLRLL : EfficientHigh.check ruleR01RLLLRLL boxR01RLLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRLL boxR01RLLLRLL).symm.trans geometryR01RLLLRLL) hit
theorem geometryR01RLLLRLRL : EfficientHigh.check ruleR01RLLLRLRL boxR01RLLLRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRLRL boxR01RLLLRLRL).symm.trans geometryR01RLLLRLRL) hit
theorem geometryR01RLLLRLRRL : EfficientHigh.check ruleR01RLLLRLRRL boxR01RLLLRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRLRRL boxR01RLLLRLRRL).symm.trans geometryR01RLLLRLRRL) hit
theorem geometryR01RLLLRLRRRL : EfficientHigh.check ruleR01RLLLRLRRRL boxR01RLLLRLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RLLLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRLRRRL boxR01RLLLRLRRRL).symm.trans geometryR01RLLLRLRRRL) hit
theorem geometryR01RLLLRLRRRR : EfficientHigh.check ruleR01RLLLRLRRRR boxR01RLLLRLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RLLLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRLRRRR boxR01RLLLRLRRRR).symm.trans geometryR01RLLLRLRRRR) hit
theorem areaR01RLLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLRLRRR 4 hit with left | right
  · exact areaR01RLLLRLRRRL p w left
  · exact areaR01RLLLRLRRRR p w right
theorem areaR01RLLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLRLRR 0 hit with left | right
  · exact areaR01RLLLRLRRL p w left
  · exact areaR01RLLLRLRRR p w right
theorem areaR01RLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLRLR 6 hit with left | right
  · exact areaR01RLLLRLRL p w left
  · exact areaR01RLLLRLRR p w right
theorem areaR01RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLRL 8 hit with left | right
  · exact areaR01RLLLRLL p w left
  · exact areaR01RLLLRLR p w right
theorem geometryR01RLLLRRL : EfficientHigh.check ruleR01RLLLRRL boxR01RLLLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRRL boxR01RLLLRRL).symm.trans geometryR01RLLLRRL) hit
theorem geometryR01RLLLRRRL : EfficientHigh.check ruleR01RLLLRRRL boxR01RLLLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RLLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRRRL boxR01RLLLRRRL).symm.trans geometryR01RLLLRRRL) hit
theorem geometryR01RLLLRRRR : EfficientHigh.check ruleR01RLLLRRRR boxR01RLLLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RLLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLLRRRR boxR01RLLLRRRR).symm.trans geometryR01RLLLRRRR) hit
theorem areaR01RLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLRRR 6 hit with left | right
  · exact areaR01RLLLRRRL p w left
  · exact areaR01RLLLRRRR p w right
theorem areaR01RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLRR 8 hit with left | right
  · exact areaR01RLLLRRL p w left
  · exact areaR01RLLLRRR p w right
theorem areaR01RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLLR 5 hit with left | right
  · exact areaR01RLLLRL p w left
  · exact areaR01RLLLRR p w right
theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLL 3 hit with left | right
  · exact areaR01RLLLL p w left
  · exact areaR01RLLLR p w right
theorem geometryR01RLLR : EfficientHigh.check ruleR01RLLR boxR01RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLR boxR01RLLR).symm.trans geometryR01RLLR) hit
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 2 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right
theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit
theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 2 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit
theorem geometryR01RRLR : EfficientHigh.check ruleR01RRLR boxR01RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLR boxR01RRLR).symm.trans geometryR01RRLR) hit
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 2 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (273,88,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLLL : EfficientHigh.check ruleR02RLLL boxR02RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLL boxR02RLLL).symm.trans geometryR02RLLL) hit
theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 2 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right
theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit
theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 2 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (273,88,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (273,88,7,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0273B000
