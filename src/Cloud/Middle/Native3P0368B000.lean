import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0368B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def boxR00L : Box := [(63668139768255964,66026219018932111),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def boxR00LL : Box := [(63668139768255964,66026219018932111),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR00LR : Box := [(63668139768255964,66026219018932111),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 7, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 11 true) .terminal (.cut 0 5 true (.side 7 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)))⟩] .done
def boxR00R : Box := [(63668139768255964,66026219018932111),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01L : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01LL : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨59325683544398592,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12731910493529344,[1, 0, 9, 2, 10, 11]⟩,.terminal⟩] .done
def boxR01LR : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01LRL : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01LRR : Box := [(66026219018932111,70742377520284405),(113187804032455044,127336279536511924),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01R : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01RL : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨59325683544398592,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12731910493529344,[1, 0, 9, 2, 10, 11]⟩,.terminal⟩] .done
def boxR01RR : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR01RRL : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 1, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(66026219018932111,70742377520284405),(127336279536511924,141484755040568805),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]
def boxR02 : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]
def boxR02L : Box := [(70742377520284405,75458536021636699),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(70742377520284405,75458536021636699),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]
def boxR02RL : Box := [(70742377520284405,75458536021636699),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 6, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR02RR : Box := [(70742377520284405,75458536021636699),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 6, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)
def boxR03 : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744)]
def boxR03L : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 3, 1, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR03R : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 3, 1, 6, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,0),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def boxR04L : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def boxR04LL : Box := [(70742377520284405,75458536021636699),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def boxR04LLL : Box := [(70742377520284405,75458536021636699),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR04LLR : Box := [(70742377520284405,75458536021636699),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR04LR : Box := [(70742377520284405,75458536021636699),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(70742377520284405,75458536021636699),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-4305441243766195,0),(4079545190056917,5439393586742556),(-4305441243766195,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def boxR05L : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨6693921672167680,[0, 8, 2, 5, 11]⟩,.terminal⟩,⟨⟨9261801469161216,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨42079689951020288,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7328259273411328,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2996172268832256,[0, 2, 10, 11, 6]⟩,.terminal⟩,⟨⟨3697749403335168,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done
def boxR05R : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def boxR05RL : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def boxR05RLL : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨6693921672167680,[0, 8, 2, 5, 11]⟩,.terminal⟩,⟨⟨9261801469161216,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨42079689951020288,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7328259273411328,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2996172268832256,[0, 2, 10, 11, 6]⟩,.terminal⟩,⟨⟨3697749403335168,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done
def boxR05RLR : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def boxR05RR : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def boxR05RRL : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨6693921672167680,[0, 8, 2, 5, 11]⟩,.terminal⟩,⟨⟨9261801469161216,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨42079689951020288,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7328259273411328,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2996172268832256,[0, 2, 10, 11, 6]⟩,.terminal⟩,⟨⟨3697749403335168,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done
def boxR05RRR : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(-2152720621883098,0)]
def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01RL,boxR01RL),(ruleR01RRL,boxR01RRL),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05RLL,boxR05RLL),(ruleR05RRL,boxR05RRL),(ruleR05RRR,boxR05RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((368,278,0,0),boxR00),((368,330,0,0),boxR01),((368,438,0,0),boxR02),((368,623,0,0),boxR03),((368,706,1,0),boxR04),((368,842,0,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((368,330,0,0),boxR01LRL),((368,330,1,0),boxR01LRR),((368,330,2,0),boxR01RRR),((368,842,0,0),boxR05RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 368 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 368 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 368 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 368 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (368,278,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem exactR01LRL : native3View.lookup (368,330,0,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(368,330,0,0),boxR01LRL,exactR01LRL,hit⟩
theorem exactR01LRR : native3View.lookup (368,330,1,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(368,330,1,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem exactR01RRR : native3View.lookup (368,330,2,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(368,330,2,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (368,330,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (368,438,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (368,623,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (368,706,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)
theorem exactR05RLR : native3View.lookup (368,842,0,0) = some boxR05RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(368,842,0,0),boxR05RLR,exactR05RLR,hit⟩
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)
theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (368,842,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0368B000
