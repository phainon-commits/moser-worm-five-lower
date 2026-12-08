import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0624B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR00L : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨47041828434608128,[0, 7, 2, 8, 1]⟩,.terminal⟩,⟨⟨13773932261473536,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨7619001039462656,[0, 7, 8, 3, 5]⟩,.terminal⟩,⟨⟨3622832302383616,[0, 2, 8, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)
def boxR00R : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR00RL : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 5]⟩,.terminal⟩] .done
def boxR00RR : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR00RRL : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 5]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def boxR00RRR : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR01 : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR01L : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done
def boxR01R : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR01RL : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR01RLL : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]
def boxR01RR : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 4]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR02 : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def boxR02LL : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨52281808794701824,[8, 11, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3422826118099456,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨7800498528242176,[0, 2, 8, 11, 6]⟩,.terminal⟩,⟨⟨8309778707899392,[3, 4, 0, 7, 2, 8]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨242681888985088,[4, 0, 7, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def boxR02RL : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4]⟩,.terminal⟩] .done
def boxR02RR : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def boxR02RRL : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨52281808794701824,[8, 11, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3422826118099456,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨7800498528242176,[0, 2, 8, 11, 6]⟩,.terminal⟩,⟨⟨8309778707899392,[3, 4, 0, 7, 2, 8]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨242681888985088,[4, 0, 7, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RRR : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def boxR03 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
def boxR03L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def boxR03LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
def boxR04L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def boxR04LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1]⟩,.terminal⟩] .done
def boxR04LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
def boxR05L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def boxR05LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1]⟩,.terminal⟩] .done
def boxR05LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR06 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
def boxR06L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def boxR06LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02RL,boxR02RL),(ruleR02RRL,boxR02RRL),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06LL,boxR06LL),(ruleR06LR,boxR06LR),(ruleR06R,boxR06R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((624,23,0,0),boxR00),((624,36,0,0),boxR01),((624,116,0,0),boxR02),((624,141,0,0),boxR03),((624,141,1,0),boxR04),((624,141,2,0),boxR05),((624,141,3,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((624,23,0,0),boxR00RRR),((624,36,0,0),boxR01RLR),((624,116,0,0),boxR02RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 624 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 624 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 624 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 624 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem exactR00RRR : native3View.lookup (624,23,0,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(624,23,0,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (624,23,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (624,36,0,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(624,36,0,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (624,36,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem exactR02RRR : native3View.lookup (624,116,0,0) = some boxR02RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(624,116,0,0),boxR02RRR,exactR02RRR,hit⟩
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (624,116,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (624,141,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (624,141,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (624,141,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (624,141,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0624B000
