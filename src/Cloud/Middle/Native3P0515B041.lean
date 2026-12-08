import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0515B041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def boxR00RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR00RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def boxR00RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def boxR00RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(2152720621883097,4305441243766194)]
def boxR01 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR01L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done))
def boxR01R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR01RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR01RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR01RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR01RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR01RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR01RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR02L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done))
def boxR02R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR02RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR02RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)
def boxR02RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR02RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR02RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def boxR02RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR03L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR03LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR03LR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR03LRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03LRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR03R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR03RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done
def boxR03RR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR03RRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done
def boxR03RRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR04LR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04LRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04LRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR04RR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04RRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def boxR04RRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,2152720621883097)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR05L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]
def boxR05RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR05RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def boxR05RRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)
def boxR05RRR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def boxR06 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR06L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]
def boxR06RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR06RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (2,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR01L,boxR01L),(ruleR01RLR,boxR01RLR),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLR,boxR02RLR),(ruleR02RRR,boxR02RRR),(ruleR03LL,boxR03LL),(ruleR03LRL,boxR03LRL),(ruleR03RL,boxR03RL),(ruleR03RRL,boxR03RRL),(ruleR04LL,boxR04LL),(ruleR04RL,boxR04RL),(ruleR04RRR,boxR04RRR),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RRL,boxR05RRL),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RR,boxR06RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((515,2542,2,0),boxR00),((515,2545,0,0),boxR01),((515,2545,1,0),boxR02),((515,2627,0,0),boxR03),((515,2627,1,0),boxR04),((515,2698,0,0),boxR05),((515,2698,1,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((515,2542,1,0),boxR00RRL),((515,2542,2,0),boxR00RRR),((515,2545,0,0),boxR01RLL),((515,2545,1,0),boxR01RRL),((515,2545,2,0),boxR02RRL),((515,2627,0,0),boxR03LRR),((515,2627,1,0),boxR03RRR),((515,2627,2,0),boxR04LRL),((515,2627,3,0),boxR04LRR),((515,2627,4,0),boxR04RRL),((515,2698,0,0),boxR05RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 515 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 515 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 515 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 515 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem exactR00RRL : native3View.lookup (515,2542,1,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2542,1,0),boxR00RRL,exactR00RRL,hit⟩
theorem exactR00RRR : native3View.lookup (515,2542,2,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2542,2,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (515,2542,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem exactR01RLL : native3View.lookup (515,2545,0,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2545,0,0),boxR01RLL,exactR01RLL,hit⟩
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem exactR01RRL : native3View.lookup (515,2545,1,0) = some boxR01RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2545,1,0),boxR01RRL,exactR01RRL,hit⟩
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (515,2545,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem exactR02RRL : native3View.lookup (515,2545,2,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2545,2,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (515,2545,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)
theorem exactR03LRR : native3View.lookup (515,2627,0,0) = some boxR03LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2627,0,0),boxR03LRR,exactR03LRR,hit⟩
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem exactR03RRR : native3View.lookup (515,2627,1,0) = some boxR03RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2627,1,0),boxR03RRR,exactR03RRR,hit⟩
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (515,2627,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem exactR04LRL : native3View.lookup (515,2627,2,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2627,2,0),boxR04LRL,exactR04LRL,hit⟩
theorem exactR04LRR : native3View.lookup (515,2627,3,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2627,3,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem exactR04RRL : native3View.lookup (515,2627,4,0) = some boxR04RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2627,4,0),boxR04RRL,exactR04RRL,hit⟩
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (515,2627,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)
theorem exactR05RRR : native3View.lookup (515,2698,0,0) = some boxR05RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 10 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2698,0,0),boxR05RRR,exactR05RRR,hit⟩
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (515,2698,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (515,2698,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0515B041
