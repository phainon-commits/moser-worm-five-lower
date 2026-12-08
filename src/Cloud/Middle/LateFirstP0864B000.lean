import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0864B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(0,4415151812992701),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR00L : Box := [(56593902016227524,57772941641565597),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(0,4415151812992701),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(0,4415151812992701),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def boxR00RL : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(0,2207575906496350),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR00RR : Box := [(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(1231158037333527,5439393586742556),(-14716367106074326,-12916323731298583),(2207575906496350,4415151812992701),(-15817627639211621,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1]⟩,.terminal⟩] .done
def boxR01 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def boxR01LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01LRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def boxR01LRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8025761853577487,-6165601548671841),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01LRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-6165601548671841,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR01LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8025761853577487,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def boxR02L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def boxR02LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def boxR02LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def boxR02LRL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02LRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def boxR02LRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-8393361507834155,-6349401375800175),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02LRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-6349401375800175,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR02LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8393361507834155,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def boxR04 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨19937092666989312,[9, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨1318237282371072,[2, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨50802264088567552,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def boxR05L : Box := [(63668139768255964,64847179393594037),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩] .done
def boxR05R : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def boxR05RL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR05RR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-3229080932824647,-2152720621883098)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨52079554813106688,[9, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨19978039224821248,[9, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,1768559438007110),(8159090380113834,9518938776799473),(-10697016848492858,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-6996342021120067,-6458161865649292)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-7491237179852257,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)
def boxR09 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-9109780445613387,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8849577591238666),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done
def boxR10 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-9093399592760745,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8946778241564249),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,.terminal⟩] .done
def boxR11 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(12238635570170752,13598483966856391),(-8194918496733404,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5518233241531334),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨63371875965320704,[2, 1, 3, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨8685718072607232,[2, 1, 3, 12, 0, 9]⟩,.terminal⟩] .done
def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-12036845663970925,-8610882487532389),(5439393586742556,10878787173485113),(-15920899862410839,-12916323731298583),(-1699810495857050,-1359848396685640),(-6458161865649292,-4305441243766195)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,0) .done .done) .done)
def boxR13 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(19037877553598947,21757574346970226),(-8133648645098894,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6461819509122656),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 4, 12, 0, 9]⟩,.terminal⟩] .done
def boxR14 : Box := [(66026219018932111,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-12280758458061490,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-679924198342820,0),(-4843621399236970,-4305441243766195)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-11874198703860394,-8610882487532389),(-1699810495857050,-1359848396685640),(-2152720621883098,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRRL,boxR01LRRL),(ruleR01LRRR,boxR01LRRR),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02LRRL,boxR02LRRL),(ruleR02LRRR,boxR02LRRR),(ruleR02R,boxR02R),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RR,boxR05RR),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((864,231,9,0),boxR00),((864,310,0,0),boxR01),((864,310,1,0),boxR02),((864,767,0,0),boxR03),((864,767,6,0),boxR04),((864,795,0,0),boxR05),((864,795,2,0),boxR06),((864,873,0,0),boxR07),((864,873,3,0),boxR08),((864,1855,1,0),boxR09),((864,1950,1,0),boxR10),((864,3075,7,0),boxR11),((864,3092,0,0),boxR12),((864,3194,6,0),boxR13),((864,3220,0,0),boxR14),((864,3987,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 864 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 864 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (864,231,9,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRRL : EfficientHigh.check ruleR01LRRL boxR01LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRL boxR01LRRL).symm.trans geometryR01LRRL) hit
theorem geometryR01LRRR : EfficientHigh.check ruleR01LRRR boxR01LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRRR boxR01LRRR).symm.trans geometryR01LRRR) hit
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
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (864,310,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit
theorem geometryR02LRRL : EfficientHigh.check ruleR02LRRL boxR02LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRL boxR02LRRL).symm.trans geometryR02LRRL) hit
theorem geometryR02LRRR : EfficientHigh.check ruleR02LRRR boxR02LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRR boxR02LRRR).symm.trans geometryR02LRRR) hit
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 6 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (864,310,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (864,767,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (864,767,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (864,795,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (864,795,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (864,873,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (864,873,3,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (864,1855,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (864,1950,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (864,3075,7,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (864,3092,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (864,3194,6,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (864,3220,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (864,3987,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0864B000
