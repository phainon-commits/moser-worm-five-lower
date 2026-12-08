import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0593B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(304192223337222931,311266461089251372),(5305678314021330,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-7226113512380687),(2719696793371278,5439393586742556),(-2649144842760773,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def boxR01L : Box := [(56593902016227524,57772941641565597),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(57772941641565597,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RL : Box := [(57772941641565597,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RLLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01RLLR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RLR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RLRL : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01RLRR : Box := [(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RR : Box := [(57772941641565597,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(58951981266903670,60131020892241743),(311266461089251372,318340698841279812),(0,7074237752028440),(8839014578456653,9178976677628063),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-6324933138880685),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(61310060517579817,63668139768255964),(297117985585194491,311266461089251372),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-3609694909140505,0),(-10736436675887247,-8610882487532389),(4099704562996923,10289256614775091),(-6160992744957175,-2869975427753168)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR04L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR04LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR04LLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR04LLLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR04LLLLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
def ruleR04LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04LLLLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR04LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04LLLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def ruleR04LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR04LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,10878787173485113),(-3229080932824647,-2152720621883098),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060879418479766,-10878787173485114),(-8610882487532389,-320873186826833),(0,10878787173485113),(-8610882487532389,-439067096599425)]
def boxR05L : Box := [(56593902016227524,58951981266903670),(297117985585194491,311266461089251372),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060879418479766,-10878787173485114),(-8610882487532389,-320873186826833),(0,10878787173485113),(-8610882487532389,-439067096599425)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨42060854469202432,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29996739568725504,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(58951981266903670,61310060517579817),(297117985585194491,311266461089251372),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060879418479766,-10878787173485114),(-8610882487532389,-320873186826833),(0,10878787173485113),(-8610882487532389,-439067096599425)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060895991726395,-10878787173485114),(-8610882487532389,-320850848972681),(0,10878787173485113),(-8468054248086050,0)]
def boxR06L : Box := [(56593902016227524,58951981266903670),(297117985585194491,311266461089251372),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060895991726395,-10878787173485114),(-8610882487532389,-320850848972681),(0,10878787173485113),(-8468054248086050,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨42060854469202432,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29996739568725504,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(58951981266903670,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060895991726395,-10878787173485114),(-8610882487532389,-320850848972681),(0,10878787173485113),(-8468054248086050,0)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 11, 3, 5]⟩,(.cut 1 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)
def boxR07 : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR07L : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR07LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR07LLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR07LLLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR07LLLLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07LLLLL : FullHigh.Rule := .corner [⟨⟨42060854469202432,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29996739568725504,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR07LLLLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR07LLLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR07LLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR07LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07LR : FullHigh.Rule := .corner [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR07R : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08L : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08LLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08LLLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08LLLLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08LLLLL : FullHigh.Rule := .corner [⟨⟨42060854469202432,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨29996739568725504,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LLLLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,325414936593308252),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR08LLLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def boxR08LLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08LR : FullHigh.Rule := .corner [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08R : Box := [(56593902016227524,61310060517579817),(311266461089251372,325414936593308252),(0,28296951008113761),(0,5439393586742556),(-1076360310941549,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨44254140042141696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨27803453995786240,[0, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RLLL,boxR01RLLL),(ruleR01RLLR,boxR01RLLR),(ruleR01RLRL,boxR01RLRL),(ruleR01RLRR,boxR01RLRR),(ruleR01RR,boxR01RR),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04LLLLL,boxR04LLLLL),(ruleR04LLLLR,boxR04LLLLR),(ruleR04LLLR,boxR04LLLR),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07LLLLL,boxR07LLLLL),(ruleR07LLLLR,boxR07LLLLR),(ruleR07LLLR,boxR07LLLR),(ruleR07LLR,boxR07LLR),(ruleR07LR,boxR07LR),(ruleR07R,boxR07R),(ruleR08LLLLL,boxR08LLLLL),(ruleR08LLLLR,boxR08LLLLR),(ruleR08LLLR,boxR08LLLR),(ruleR08LLR,boxR08LLR),(ruleR08LR,boxR08LR),(ruleR08R,boxR08R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((593,2451,0,0),boxR00),((593,2459,2,0),boxR01),((593,2467,1,0),boxR02),((593,2474,0,0),boxR03),((593,2474,2,0),boxR04),((593,2482,0,0),boxR05),((593,2482,1,0),boxR06),((593,2482,3,0),boxR07),((593,2482,4,0),boxR08)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 593 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 593 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (593,2451,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLLL : EfficientHigh.check ruleR01RLLL boxR01RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLL boxR01RLLL).symm.trans geometryR01RLLL) hit
theorem geometryR01RLLR : EfficientHigh.check ruleR01RLLR boxR01RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLR boxR01RLLR).symm.trans geometryR01RLLR) hit
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 2 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right
theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit
theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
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
theorem source_R01 : stationaryView.lookup (593,2459,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (593,2467,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (593,2474,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLLLL : EfficientHigh.check ruleR04LLLLL boxR04LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLL boxR04LLLLL).symm.trans geometryR04LLLLL) hit
theorem geometryR04LLLLR : EfficientHigh.check ruleR04LLLLR boxR04LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLLR boxR04LLLLR).symm.trans geometryR04LLLLR) hit
theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLL 7 hit with left | right
  · exact areaR04LLLLL p w left
  · exact areaR04LLLLR p w right
theorem geometryR04LLLR : EfficientHigh.check ruleR04LLLR boxR04LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLR boxR04LLLR).symm.trans geometryR04LLLR) hit
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 2 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (593,2474,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (593,2482,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (593,2482,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07LLLLL : EfficientHigh.check ruleR07LLLLL boxR07LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLL boxR07LLLLL).symm.trans geometryR07LLLLL) hit
theorem geometryR07LLLLR : EfficientHigh.check ruleR07LLLLR boxR07LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLR boxR07LLLLR).symm.trans geometryR07LLLLR) hit
theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLL 0 hit with left | right
  · exact areaR07LLLLL p w left
  · exact areaR07LLLLR p w right
theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit
theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 2 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right
theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right
theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (593,2482,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08LLLLL : EfficientHigh.check ruleR08LLLLL boxR08LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR08LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLL boxR08LLLLL).symm.trans geometryR08LLLLL) hit
theorem geometryR08LLLLR : EfficientHigh.check ruleR08LLLLR boxR08LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR08LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLR boxR08LLLLR).symm.trans geometryR08LLLLR) hit
theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLL 0 hit with left | right
  · exact areaR08LLLLL p w left
  · exact areaR08LLLLR p w right
theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit
theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 2 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right
theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit
theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right
theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (593,2482,4,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
end FifthStrict.CloudMiddle.LateFirstP0593B004
