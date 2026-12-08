import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0529B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-3835343264870276,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2499200915903189),(-11785487158688421,-9318908156758081),(0,2719696793371278),(-4305441243766195,-570717762058600)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-3835343264870276,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-2499200915903189),(-11785487158688421,-9318908156758081),(0,2719696793371278),(-4305441243766195,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02L : Box := [(56593902016227524,57772941641565597),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLLLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done
def boxR02RLLLLR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done
def boxR02RLLLR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLLRL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLLRLL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR02RLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR02RLLLRLR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def boxR02RLLLRLRL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR02RLLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done
def boxR02RLLLRLRR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def ruleR02RLLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02RLLLRR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLLLRRL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR02RLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR02RLLLRRR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def boxR02RLLLRRRL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]
def ruleR02RLLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done
def boxR02RLLLRRRR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]
def ruleR02RLLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02RLLR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02RLR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def boxR02RLRL : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done
def boxR02RLRR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02RR : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨39446233123133952,[4, 0, 6, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨32611360914793984,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done
def boxR03 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1345450388676937,-1076360310941549)]
def boxR03L : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-4036351166030808),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1345450388676937,-1076360310941549)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨43126717349084160,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨17954990290490880,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨4609095183628800,[10, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨6366791214724096,[10, 1, 3, 5, 0, 6, 2]⟩,.terminal⟩] .done
def boxR03R : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(2652839157010665,3537118876014220),(-2719696793371279,-1359848396685640),(-4036351166030808,-3767261088295421),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1345450388676937,-1076360310941549)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨60200072440753920,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨11857521597174016,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def boxR04L : Box := [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-6189071787913905),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨69183547459881728,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨771951193921280,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨540320671708672,[3, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨613966033698816,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨947808678717440,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done
def boxR04R : Box := [(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def boxR04RL : Box := [(70742377520284405,75458536021636699),(338679132378361577,339121272237863355),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨69183547459881728,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨771951193921280,[3, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨540320671708672,[3, 5, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨613966033698816,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨947808678717440,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done
def boxR04RR : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def boxR04RRL : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def boxR04RRLL : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR04RRLL : FullHigh.Rule := .corner [⟨⟨17196064166898432,[3, 5, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14286170305816576,[3, 5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨40575359565212928,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done
def boxR04RRLR : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR04RRR : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-679924198342820,0),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]
def boxR04RRRL : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-679924198342820,0),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR04RRRL : FullHigh.Rule := .corner [⟨⟨18344253886898944,[3, 5, 12, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15240064971718656,[3, 5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨38473275179310336,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done
def boxR04RRRR : Box := [(70742377520284405,75458536021636699),(339121272237863355,339563412097365133),(3537118876014220,7074237752028440),(-679924198342820,0),(-6189071787913905,-5919981710178518),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]
def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RLLLLL,boxR02RLLLLL),(ruleR02RLLLLR,boxR02RLLLLR),(ruleR02RLLLRLL,boxR02RLLLRLL),(ruleR02RLLLRLRL,boxR02RLLLRLRL),(ruleR02RLLLRLRR,boxR02RLLLRLRR),(ruleR02RLLLRRL,boxR02RLLLRRL),(ruleR02RLLLRRRL,boxR02RLLLRRRL),(ruleR02RLLLRRRR,boxR02RLLLRRRR),(ruleR02RLLR,boxR02RLLR),(ruleR02RLRL,boxR02RLRL),(ruleR02RLRR,boxR02RLRR),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RRLL,boxR04RRLL),(ruleR04RRLR,boxR04RRLR),(ruleR04RRRL,boxR04RRRL),(ruleR04RRRR,boxR04RRRR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((529,198,0,0),boxR00),((529,198,1,0),boxR01),((529,262,6,0),boxR02),((529,1271,7,0),boxR04)]
private def batchLook_tailAdaptiveView : List (Later.SourceId × Box) := [((529,560,1,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart stationaryView 529 batchLook_stationaryView && CloudMiddle.checkLookupPart tailAdaptiveView 529 batchLook_tailAdaptiveView)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 529 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_tailAdaptiveView : CloudMiddle.checkLookupPart tailAdaptiveView 529 batchLook_tailAdaptiveView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (529,198,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (529,198,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLLLLL : EfficientHigh.check ruleR02RLLLLL boxR02RLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLLL boxR02RLLLLL).symm.trans geometryR02RLLLLL) hit
theorem geometryR02RLLLLR : EfficientHigh.check ruleR02RLLLLR boxR02RLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLLR boxR02RLLLLR).symm.trans geometryR02RLLLLR) hit
theorem areaR02RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLL 5 hit with left | right
  · exact areaR02RLLLLL p w left
  · exact areaR02RLLLLR p w right
theorem geometryR02RLLLRLL : EfficientHigh.check ruleR02RLLLRLL boxR02RLLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRLL boxR02RLLLRLL).symm.trans geometryR02RLLLRLL) hit
theorem geometryR02RLLLRLRL : EfficientHigh.check ruleR02RLLLRLRL boxR02RLLLRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRLRL boxR02RLLLRLRL).symm.trans geometryR02RLLLRLRL) hit
theorem geometryR02RLLLRLRR : EfficientHigh.check ruleR02RLLLRLRR boxR02RLLLRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RLLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRLRR boxR02RLLLRLRR).symm.trans geometryR02RLLLRLRR) hit
theorem areaR02RLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLRLR 6 hit with left | right
  · exact areaR02RLLLRLRL p w left
  · exact areaR02RLLLRLRR p w right
theorem areaR02RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLRL 8 hit with left | right
  · exact areaR02RLLLRLL p w left
  · exact areaR02RLLLRLR p w right
theorem geometryR02RLLLRRL : EfficientHigh.check ruleR02RLLLRRL boxR02RLLLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRRL boxR02RLLLRRL).symm.trans geometryR02RLLLRRL) hit
theorem geometryR02RLLLRRRL : EfficientHigh.check ruleR02RLLLRRRL boxR02RLLLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RLLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRRRL boxR02RLLLRRRL).symm.trans geometryR02RLLLRRRL) hit
theorem geometryR02RLLLRRRR : EfficientHigh.check ruleR02RLLLRRRR boxR02RLLLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RLLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRRRR boxR02RLLLRRRR).symm.trans geometryR02RLLLRRRR) hit
theorem areaR02RLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLRRR 6 hit with left | right
  · exact areaR02RLLLRRRL p w left
  · exact areaR02RLLLRRRR p w right
theorem areaR02RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLRR 8 hit with left | right
  · exact areaR02RLLLRRL p w left
  · exact areaR02RLLLRRR p w right
theorem areaR02RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLR 5 hit with left | right
  · exact areaR02RLLLRL p w left
  · exact areaR02RLLLRR p w right
theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLL 3 hit with left | right
  · exact areaR02RLLLL p w left
  · exact areaR02RLLLR p w right
theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 2 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right
theorem geometryR02RLRL : EfficientHigh.check ruleR02RLRL boxR02RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRL boxR02RLRL).symm.trans geometryR02RLRL) hit
theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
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
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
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
theorem source_R02 : stationaryView.lookup (529,262,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : tailAdaptiveView.lookup (529,560,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_tailAdaptiveView 0 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit
theorem geometryR04RRLL : EfficientHigh.check ruleR04RRLL boxR04RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLL boxR04RRLL).symm.trans geometryR04RRLL) hit
theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 8 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right
theorem geometryR04RRRL : EfficientHigh.check ruleR04RRRL boxR04RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRL boxR04RRRL).symm.trans geometryR04RRRL) hit
theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 8 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (529,1271,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
end FifthStrict.CloudMiddle.LateFirstP0529B000
