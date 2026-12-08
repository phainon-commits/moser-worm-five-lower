import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17504348197571736,17678029156913308),(-9212510075129499,-9149062643003164),(14618370264370620,14919294261252058),(-10669250175206283,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1906216636710928)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16452221576081083,17678029156913308),(-9596862399424045,-9149062643003164),(14618370264370620,14958332363542030),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-2152720621883098,-1062514444247160)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(14618370264370620,14958332363542030),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-418711546859651)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨10686302271270144,[2, 7, 3, 11, 12, 0]⟩,.terminal⟩,⟨⟨10086997803298816,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨36274155415958272,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨15010138547400704,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done
def boxR03 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(18357953355256127,19037877553598947),(-8879972565267777,-8610882487532389),(13598483966856391,14278408165199210),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]
def boxR03L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(18357953355256127,19037877553598947),(-8879972565267777,-8610882487532389),(13598483966856391,13938446066027800),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR03R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(18357953355256127,19037877553598947),(-8879972565267777,-8610882487532389),(13938446066027800,14278408165199210),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(70152857707615368,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13938446066027800),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def boxR04L : Box := [(70152857707615368,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def boxR04LL : Box := [(70152857707615368,70447617613949886),(343100530973379353,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 5]⟩,.terminal⟩] .done
def boxR04LR : Box := [(70447617613949886,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def boxR04LRL : Box := [(70447617613949886,70742377520284405),(343100530973379353,343542670832881130),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 5]⟩,.terminal⟩] .done
def boxR04LRR : Box := [(70447617613949886,70742377520284405),(343542670832881130,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def boxR04LRRL : Box := [(70447617613949886,70742377520284405),(343542670832881130,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]
def ruleR04LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done
def boxR04LRRR : Box := [(70447617613949886,70742377520284405),(343542670832881130,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]
def boxR04LRRRL : Box := [(70447617613949886,70742377520284405),(343542670832881130,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8678155006966236),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR04LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 5]⟩,.terminal⟩] .done
def boxR04LRRRR : Box := [(70447617613949886,70742377520284405),(343542670832881130,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8678155006966236,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR04LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(70152857707615368,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13768465016442095,13938446066027800),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13938446066027800),(-9687242798473938,-9552697759606245),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]
def boxR05L : Box := [(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13598483966856391,13768465016442095),(-9687242798473938,-9552697759606245),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done
def boxR05R : Box := [(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-8745427526400083,-8610882487532389),(13768465016442095,13938446066027800),(-9687242798473938,-9552697759606245),(4759469388399736,5439393586742556),(-3229080932824647,-2152720621883098)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 5]⟩,.terminal⟩] .done
def boxR06 : Box := [(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨40483410863021824,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨31336445231790336,[4, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨237737943115776,[4, 0, 9, 2, 7, 11]⟩,.terminal⟩] .done
def boxR07 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨55088772977061888,[0, 2, 7, 10, 11, 1, 8, 4]⟩,.terminal⟩,⟨⟨16968821060866048,[7, 10, 11, 8, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR08 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR09 : Box := [(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR09L : Box := [(68384298269608258,68973818082277294),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR09R : Box := [(68973818082277294,69563337894946331),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR09RL : Box := [(68973818082277294,69563337894946331),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR09RLL : Box := [(68973818082277294,69563337894946331),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR09RLLL : Box := [(68973818082277294,69563337894946331),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def ruleR09RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done
def boxR09RLLR : Box := [(68973818082277294,69563337894946331),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR09RLLRL : Box := [(68973818082277294,69563337894946331),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR09RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR09RLLRR : Box := [(68973818082277294,69563337894946331),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR09RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR09RLR : Box := [(68973818082277294,69563337894946331),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,13938446066027800),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR09RR : Box := [(68973818082277294,69563337894946331),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13938446066027800,14278408165199210),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR10L : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR10LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9687242798473938,-9418152720738551),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 4, 5]⟩,(.rotate 4 .terminal)⟩] .done
def boxR10LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9418152720738551,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR10LR : FullHigh.Rule := .corner [⟨⟨20319643321261568,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14043229669009664,[7, 1, 3, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21877813413721088,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨4814499069737984,[5, 0, 9, 6, 2, 7, 10, 3]⟩,.terminal⟩,⟨⟨1027148012370176,[7, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5582864659689216,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4392395892138240,[7, 3, 8, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR10R : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨20319643321261568,[7, 1, 3, 8, 4, 5, 0, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14043229669009664,[7, 1, 3, 8, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21877813413721088,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨4814499069737984,[5, 0, 9, 6, 2, 7, 10, 3]⟩,.terminal⟩,⟨⟨1027148012370176,[7, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5582864659689216,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4392395892138240,[7, 3, 8, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR11L : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-9149062643003164,-8879972565267777),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR11R : Box := [(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8879972565267777,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)
def boxR12 : Box := [(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,3537118876014220),(14329165624511520,14958332363542030),(-8847725711071893,-8610882487532389),(12238635570170752,12939528438306617),(-9687242798473938,-9420990709079733),(2719696793371278,4079545190056917),(-4305441243766195,-3396600427444020)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done
def boxR13 : Box := [(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(14329035200266311,14958332363542030),(-8847774710235838,-8610882487532389),(12238635570170752,12939636524697674),(-9687242798473938,-9421029620180514),(4079545190056917,5439393586742556),(-4200565739099633,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12098586051694501,12238635570170752),(-10281408101632480,-10225422953944712),(12238635570170752,12665351454720122),(-11839963420357035,-11597039977032609),(2719696793371278,3766950520065117),(-4305441243766195,-4082023070571896)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨30815745538146816,[7, 1, 3, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨17565956278584832,[2, 7, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨23675892221196288,[1, 8, 5, 12, 0, 9, 2, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LRL,boxR04LRL),(ruleR04LRRL,boxR04LRRL),(ruleR04LRRRL,boxR04LRRRL),(ruleR04LRRRR,boxR04LRRRR),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09RLLL,boxR09RLLL),(ruleR09RLLRL,boxR09RLLRL),(ruleR09RLLRR,boxR09RLLRR),(ruleR09RLR,boxR09RLR),(ruleR09RR,boxR09RR),(ruleR10LL,boxR10LL),(ruleR10LR,boxR10LR),(ruleR10R,boxR10R),(ruleR11L,boxR11L),(ruleR11R,boxR11R),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((880,11881,7,0),boxR00),((880,11881,8,0),boxR01),((880,11881,9,0),boxR02),((880,11894,0,0),boxR03),((880,11898,0,0),boxR04),((880,11900,0,0),boxR05),((880,11970,5,0),boxR06),((880,12021,3,0),boxR07),((880,12166,7,0),boxR08),((880,12168,6,0),boxR09),((880,12170,7,0),boxR10),((880,12205,13,0),boxR11),((880,12219,8,0),boxR12),((880,12219,20,0),boxR13),((880,12232,2,0),boxR14),((880,12273,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (880,11881,7,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (880,11881,8,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (880,11881,9,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (880,11894,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit
theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit
theorem geometryR04LRRL : EfficientHigh.check ruleR04LRRL boxR04LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRL boxR04LRRL).symm.trans geometryR04LRRL) hit
theorem geometryR04LRRRL : EfficientHigh.check ruleR04LRRRL boxR04LRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRL boxR04LRRRL).symm.trans geometryR04LRRRL) hit
theorem geometryR04LRRRR : EfficientHigh.check ruleR04LRRRR boxR04LRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRR boxR04LRRRR).symm.trans geometryR04LRRRR) hit
theorem areaR04LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRRR 4 hit with left | right
  · exact areaR04LRRRL p w left
  · exact areaR04LRRRR p w right
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRR 7 hit with left | right
  · exact areaR04LRRL p w left
  · exact areaR04LRRR p w right
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (880,11898,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (880,11900,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (880,11970,5,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (880,12021,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (880,12166,7,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RLLL : EfficientHigh.check ruleR09RLLL boxR09RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLL boxR09RLLL).symm.trans geometryR09RLLL) hit
theorem geometryR09RLLRL : EfficientHigh.check ruleR09RLLRL boxR09RLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLRL boxR09RLLRL).symm.trans geometryR09RLLRL) hit
theorem geometryR09RLLRR : EfficientHigh.check ruleR09RLLRR boxR09RLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR09RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLLRR boxR09RLLRR).symm.trans geometryR09RLLRR) hit
theorem areaR09RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLLR 6 hit with left | right
  · exact areaR09RLLRL p w left
  · exact areaR09RLLRR p w right
theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLL 7 hit with left | right
  · exact areaR09RLLL p w left
  · exact areaR09RLLR p w right
theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right
theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (880,12168,6,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit
theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (880,12170,7,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (880,12205,13,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (880,12219,8,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (880,12219,20,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (880,12232,2,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (880,12273,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0880B007
