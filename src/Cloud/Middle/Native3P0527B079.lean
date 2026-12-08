import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B079
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR00L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR00LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done
def boxR00LR : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR00LRL : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR00LRR : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR00R : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 4, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done .done)
def boxR01 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-2719696793371279,0),(0,4305441243766194)]
def boxR01L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-2719696793371279,0),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,538180155470774),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR02LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR02LRL : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR02LRR : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
def boxR02R : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR02RR : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RRL : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def boxR02RRR : Box := [(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(0,4305441243766194)]
def boxR03L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,538180155470774),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LRL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04LRR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR04R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨32114172646563584,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨39943421391364352,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR05LL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR05LLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (0,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
def boxR05LLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR05LR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR05LRL : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done
def boxR05LRR : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨32114172646563584,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨39943421391364352,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06LLL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06LLR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR06LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR06R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨32114172646563584,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨39943421391364352,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR07 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR07L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR07LL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)
def boxR07LR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def boxR07LRL : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]
def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done))
def boxR07LRR : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR07R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨32114172646563584,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨39943421391364352,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02RL,boxR02RL),(ruleR02RRR,boxR02RRR),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04R,boxR04R),(ruleR05LLL,boxR05LLL),(ruleR05LLR,boxR05LLR),(ruleR05LRL,boxR05LRL),(ruleR05LRR,boxR05LRR),(ruleR05R,boxR05R),(ruleR06LRR,boxR06LRR),(ruleR06R,boxR06R),(ruleR07LL,boxR07LL),(ruleR07LRL,boxR07LRL),(ruleR07LRR,boxR07LRR),(ruleR07R,boxR07R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((527,6091,0,0),boxR00),((527,6091,1,0),boxR01),((527,6091,2,0),boxR02),((527,6091,3,0),boxR03),((527,6103,0,0),boxR04),((527,6103,1,0),boxR05),((527,6103,2,0),boxR06),((527,6103,3,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((527,6091,0,0),boxR00LRL),((527,6091,1,0),boxR00LRR),((527,6091,2,0),boxR02LRL),((527,6091,3,0),boxR02LRR),((527,6091,4,0),boxR02RRL),((527,6103,0,0),boxR04LLL),((527,6103,1,0),boxR04LLR),((527,6103,2,0),boxR04LRL),((527,6103,3,0),boxR04LRR),((527,6103,4,0),boxR06LLL),((527,6103,5,0),boxR06LLR),((527,6103,6,0),boxR06LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 527 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 527 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 527 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 527 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem exactR00LRL : native3View.lookup (527,6091,0,0) = some boxR00LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6091,0,0),boxR00LRL,exactR00LRL,hit⟩
theorem exactR00LRR : native3View.lookup (527,6091,1,0) = some boxR00LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6091,1,0),boxR00LRR,exactR00LRR,hit⟩
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (527,6091,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (527,6091,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem exactR02LRL : native3View.lookup (527,6091,2,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6091,2,0),boxR02LRL,exactR02LRL,hit⟩
theorem exactR02LRR : native3View.lookup (527,6091,3,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6091,3,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem exactR02RRL : native3View.lookup (527,6091,4,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6091,4,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (527,6091,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (527,6091,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem exactR04LLL : native3View.lookup (527,6103,0,0) = some boxR04LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,0,0),boxR04LLL,exactR04LLL,hit⟩
theorem exactR04LLR : native3View.lookup (527,6103,1,0) = some boxR04LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,1,0),boxR04LLR,exactR04LLR,hit⟩
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem exactR04LRL : native3View.lookup (527,6103,2,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,2,0),boxR04LRL,exactR04LRL,hit⟩
theorem exactR04LRR : native3View.lookup (527,6103,3,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,3,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (527,6103,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)
theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (527,6103,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem exactR06LLL : native3View.lookup (527,6103,4,0) = some boxR06LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,4,0),boxR06LLL,exactR06LLL,hit⟩
theorem exactR06LLR : native3View.lookup (527,6103,5,0) = some boxR06LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 10 rfl
theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,5,0),boxR06LLR,exactR06LLR,hit⟩
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right
theorem exactR06LRL : native3View.lookup (527,6103,6,0) = some boxR06LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 11 rfl
theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,6103,6,0),boxR06LRL,exactR06LRL,hit⟩
theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (527,6103,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)
theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)
theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (527,6103,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0527B079
