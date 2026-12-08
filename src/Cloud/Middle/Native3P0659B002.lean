import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0659B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR00LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done))) .done) .done))
def boxR00LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR01LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def boxR01LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def boxR01LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨26849308336553216,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨556371599256064,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨30558176741420544,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨14093737360698112,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR01LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR01LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR01LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨26849308336553216,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨556371599256064,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨30558176741420544,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨14093737360698112,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def boxR01RLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def boxR01RLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨26849308336553216,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨556371599256064,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨30558176741420544,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨14093737360698112,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR01RR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR01RRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨26849308336553216,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨556371599256064,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨30558176741420544,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨14093737360698112,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))
def boxR02R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR02RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR02RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)
def boxR02RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨30772026097357824,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1409696461455872,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨15159096398179328,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨24716775080934912,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR02RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR02RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR02RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨30772026097357824,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1409696461455872,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨15159096398179328,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨24716775080934912,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR03 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨30772026097357824,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1409696461455872,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨15159096398179328,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨24716775080934912,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR03LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨30772026097357824,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1409696461455872,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨15159096398179328,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨24716775080934912,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR03R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨30772026097357824,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1409696461455872,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨15159096398179328,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨24716775080934912,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR03RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def boxR03RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨30772026097357824,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1409696461455872,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨15159096398179328,[0, 2, 12, 1, 3, 10]⟩,.terminal⟩,⟨⟨24716775080934912,[0, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR04 : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def boxR04L : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨52999208816667904,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8811059720141312,[12, 1, 9, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4384965628128256,[2, 12, 1, 9, 3, 10, 4, 0, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3047128116481024,[0, 6, 2, 12, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2815231756509440,[12, 9, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def boxR04RL : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04RR : Box := [(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨52999208816667904,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8811059720141312,[12, 1, 9, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4384965628128256,[2, 12, 1, 9, 3, 10, 4, 0, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3047128116481024,[0, 6, 2, 12, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2815231756509440,[12, 9, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def boxR05L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 1, 5, 10, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def boxR06L : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,1359848396685639),(0,2152720621883097)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LLR,boxR01LLR),(ruleR01LRR,boxR01LRR),(ruleR01RLR,boxR01RLR),(ruleR01RRL,boxR01RRL),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLR,boxR02RLR),(ruleR02RRR,boxR02RRR),(ruleR03LLR,boxR03LLR),(ruleR03LRR,boxR03LRR),(ruleR03RLR,boxR03RLR),(ruleR03RRR,boxR03RRR),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RR,boxR04RR),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((659,952,1,0),boxR00),((659,963,1,0),boxR01),((659,976,0,0),boxR02),((659,976,1,0),boxR03),((659,1030,0,0),boxR04),((659,1037,0,0),boxR05),((659,1037,1,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((659,963,1,0),boxR01LLL),((659,963,2,0),boxR01LRL),((659,963,3,0),boxR01RLL),((659,976,0,0),boxR02RRL),((659,976,1,0),boxR03LLL),((659,976,2,0),boxR03LRL),((659,976,3,0),boxR03RLL),((659,976,4,0),boxR03RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 659 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 659 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 659 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 659 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (659,952,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (659,963,1,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,963,1,0),boxR01LLL,exactR01LLL,hit⟩
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (659,963,2,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,963,2,0),boxR01LRL,exactR01LRL,hit⟩
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem exactR01RLL : native3View.lookup (659,963,3,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,963,3,0),boxR01RLL,exactR01RLL,hit⟩
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (659,963,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem exactR02RRL : native3View.lookup (659,976,0,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,976,0,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (659,976,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (659,976,1,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,976,1,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem exactR03LRL : native3View.lookup (659,976,2,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,976,2,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem exactR03RLL : native3View.lookup (659,976,3,0) = some boxR03RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,976,3,0),boxR03RLL,exactR03RLL,hit⟩
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem exactR03RRL : native3View.lookup (659,976,4,0) = some boxR03RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(659,976,4,0),boxR03RRL,exactR03RRL,hit⟩
theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (659,976,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (659,1030,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (659,1037,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (659,1037,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0659B002
