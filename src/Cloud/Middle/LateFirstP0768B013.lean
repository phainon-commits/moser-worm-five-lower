import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-8159090380113836,-5439393586742557),(-8610882487532389,-6165155512164745),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01RRL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01RRLL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-10878787173485114,-8159090380113836),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01RRLR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01RRLRL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01RRLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9418152720738551),(-8159090380113836,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR01RRLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9418152720738551,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01RRLRRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9418152720738551,-9149062643003164),(-8159090380113836,-5439393586742557),(-8610882487532389,-6517120830243005),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01RRLRRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9418152720738551,-9149062643003164),(-8159090380113836,-5439393586742557),(-6517120830243005,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4783975005196133),(-2719696793371279,0),(-2152720621883098,0)]
def boxR02L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4783975005196133),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4783975005196133),(-2719696793371279,0),(-2152720621883098,0)]
def boxR02RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,-4783975005196133),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR02RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4783975005196133),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854893526635937),(-2719696793371279,0),(-2152720621883098,0)]
def boxR03L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854893526635937),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854893526635937),(-2719696793371279,0),(-2152720621883098,0)]
def boxR03RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854893526635937),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def boxR03RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854893526635937),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854892806059997),(-2719696793371279,0),(-2152720621883098,0)]
def boxR04L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854892806059997),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854892806059997),(-2719696793371279,0),(-2152720621883098,0)]
def boxR04RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854892806059997),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR04RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854892806059997),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-6174497058655822),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]
def boxR06L : Box := [(56593902016227524,57772941641565597),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]
def boxR06RL : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)
def boxR06RR : Box := [(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-14837098163732994,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 8, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8564150255495030),(-9687242798473938,-9149062643003164),(-13199202389941098,-10878787173485114),(-14401705283853562,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR09 : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8187975026971908),(-10225422953944712,-9687242798473938),(-13579066246703021,-10878787173485114),(-14961189987577590,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩] .done
def boxR10 : Box := [(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-15478298340823853,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR11 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8881432812410954),(-2719696793371279,0),(-2152720621883098,0)]
def boxR11L : Box := [(56593902016227524,57772941641565597),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8881432812410954),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR11R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8881432812410954),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def boxR12 : Box := [(56593902016227524,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10854079345065448),(-2719696793371279,0),(-2152720621883098,0)]
def boxR12L : Box := [(56593902016227524,57772941641565597),(389083076361564214,396157314113592655),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10854079345065448),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR12R : Box := [(57772941641565597,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10854079345065448),(-2719696793371279,0),(-2152720621883098,0)]
def boxR12RL : Box := [(57772941641565597,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-10854079345065448),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] .done
def boxR12RR : Box := [(57772941641565597,58951981266903670),(389083076361564214,396157314113592655),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10854079345065448),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10189336510850516),(-2719696793371279,0),(-2152720621883098,0)]
def boxR13L : Box := [(56593902016227524,57772941641565597),(382008838609535774,389083076361564214),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10189336510850516),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR13R : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10189336510850516),(-2719696793371279,0),(-2152720621883098,0)]
def boxR13RL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-10189336510850516),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)
def boxR13RR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10189336510850516),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10333968351875624),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10333967631299684),(-2719696793371279,0),(-2152720621883098,0)]
def boxR15L : Box := [(56593902016227524,57772941641565597),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10333967631299684),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR15R : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10333967631299684),(-2719696793371279,0),(-2152720621883098,0)]
def boxR15RL : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-12916323731298583,-10333967631299684),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR15RR : Box := [(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10333967631299684),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRLL,boxR01RRLL),(ruleR01RRLRL,boxR01RRLRL),(ruleR01RRLRRL,boxR01RRLRRL),(ruleR01RRLRRRL,boxR01RRLRRRL),(ruleR01RRLRRRR,boxR01RRLRRRR),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RR,boxR04RR),(ruleR05,boxR05),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RR,boxR06RR),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11L,boxR11L),(ruleR11R,boxR11R),(ruleR12L,boxR12L),(ruleR12RL,boxR12RL),(ruleR12RR,boxR12RR),(ruleR13L,boxR13L),(ruleR13RL,boxR13RL),(ruleR13RR,boxR13RR),(ruleR14,boxR14),(ruleR15L,boxR15L),(ruleR15RL,boxR15RL),(ruleR15RR,boxR15RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,23333,2,0),boxR00),((768,23333,13,0),boxR01),((768,23333,16,0),boxR02),((768,23333,18,0),boxR03),((768,23333,19,0),boxR04),((768,23333,20,0),boxR05),((768,23333,21,0),boxR06),((768,23343,0,0),boxR07),((768,23349,0,0),boxR08),((768,23349,1,0),boxR09),((768,23349,2,0),boxR10),((768,23349,3,0),boxR11),((768,23363,4,0),boxR12),((768,23363,8,0),boxR13),((768,23363,9,0),boxR14),((768,23363,10,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,23333,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRLL : EfficientHigh.check ruleR01RRLL boxR01RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLL boxR01RRLL).symm.trans geometryR01RRLL) hit
theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit
theorem geometryR01RRLRRL : EfficientHigh.check ruleR01RRLRRL boxR01RRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRL boxR01RRLRRL).symm.trans geometryR01RRLRRL) hit
theorem geometryR01RRLRRRL : EfficientHigh.check ruleR01RRLRRRL boxR01RRLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRL boxR01RRLRRRL).symm.trans geometryR01RRLRRRL) hit
theorem geometryR01RRLRRRR : EfficientHigh.check ruleR01RRLRRRR boxR01RRLRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRRR boxR01RRLRRRR).symm.trans geometryR01RRLRRRR) hit
theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRR 6 hit with left | right
  · exact areaR01RRLRRRL p w left
  · exact areaR01RRLRRRR p w right
theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 4 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right
theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 0 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 5 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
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
theorem source_R01 : stationaryView.lookup (768,23333,13,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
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
theorem source_R02 : stationaryView.lookup (768,23333,16,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (768,23333,18,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (768,23333,19,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,23333,20,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (768,23333,21,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,23343,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,23349,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,23349,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,23349,2,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (768,23349,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit
theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (768,23363,4,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit
theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit
theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 33 rfl
theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (768,23363,8,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 34 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,23363,9,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := CloudMiddle.rule_of_checkRules batchRulesOK 35 rfl
theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit
theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 36 rfl
theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit
theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 37 rfl
theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit
theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right
theorem source_R15 : stationaryView.lookup (768,23363,10,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B013
