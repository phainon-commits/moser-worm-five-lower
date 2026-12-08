import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11301783264886261,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR00L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11301783264886261,-10763603109415486),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR00LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11301783264886261,-11032693187150874),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR00LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11032693187150874,-10763603109415486),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR00LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11032693187150874,-10763603109415486),(12238635570170752,12918559768513571),(-10763603109415486,-10494513031680099),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR00LRLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11032693187150874,-10763603109415486),(12238635570170752,12918559768513571),(-10763603109415486,-10494513031680099),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]
def ruleR00LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00LRLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11032693187150874,-10763603109415486),(12238635570170752,12918559768513571),(-10763603109415486,-10494513031680099),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00LRLR : FullHigh.Rule := .corner [⟨⟨53578511915225856,[5, 0, 9, 2, 7, 3, 11]⟩,.terminal⟩,⟨⟨18479082122702080,[0, 2, 7, 3, 11, 5]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11032693187150874,-10763603109415486),(12238635570170752,12918559768513571),(-10494513031680099,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR00R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-11301783264886261,-10763603109415486),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR01L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR01R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR01RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR01RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR01RRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12238635570170752,12918559768513571),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-11286316822901959,-10763603109415486),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11520711529396053,12238635570170752),(-8886569077713978,-8610882487532389),(10878787173485113,11982316079682723),(-11384880082330799,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1124748426489897)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨10542861729090560,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨46575468376844288,[7, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨14881472199990016,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨57791732003072,[2, 7, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,3) .done .done)
def boxR03 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10583212687349056,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def boxR04L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def boxR04LL : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨53534932312867328,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨13794897196143360,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨4727764528917248,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR04LR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def boxR04LRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,13938446066027800),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨53534932312867328,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨13794897196143360,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨4727764528917248,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR04LRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def boxR04LRRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]
def ruleR04LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR04LRRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13938446066027800,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11218749272656522),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-1076360310941549,0)]
def ruleR04LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done
def boxR04R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10621541562769711,-8610882487532389),(11218749272656522,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨53534932312867328,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨13794897196143360,[2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨4727764528917248,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10494527082910936,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10532430097950827,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]
def boxR06L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10532430097950827,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨59064180532713728,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨12993413505214208,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR06R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-10532430097950827,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(15747446424922440,16318180760227669),(-8899207259132290,-8674590047573201),(10878787173485113,11763195421396847),(-10360113008720407,-9687242798473938),(4079545190056917,5196476628601596),(-2152720621883098,-1442830102123702)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def boxR08L : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR08R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-9334987808867646,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-648401613039009)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done
def boxR10 : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR11 : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(17678029156913308,19037877553598947),(-10214306628912481,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(67205258644270184,68384298269608258),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-9872189422211385,-8610882487532389),(12238635570170752,12918559768513571),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR13 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-9737976388708221,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,-368071631497616)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10755843227113541,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def boxR14L : Box := [(67205258644270184,67794778456939221),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10755843227113541,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩] .done
def boxR14R : Box := [(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10755843227113541,-8610882487532389),(12918559768513571,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]
def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(17870327997114431,19015168242549926),(-9004681562405307,-8645860684830279),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,-1032427516432564)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRLL,boxR00LRLL),(ruleR00LRLR,boxR00LRLR),(ruleR00LRR,boxR00LRR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRL,boxR01RRL),(ruleR01RRR,boxR01RRR),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04LL,boxR04LL),(ruleR04LRL,boxR04LRL),(ruleR04LRRL,boxR04LRRL),(ruleR04LRRR,boxR04LRRR),(ruleR04R,boxR04R),(ruleR05,boxR05),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07,boxR07),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14L,boxR14L),(ruleR14R,boxR14R),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((880,11507,0,0),boxR00),((880,11507,2,0),boxR01),((880,11528,3,0),boxR02),((880,11555,7,0),boxR03),((880,11555,19,0),boxR04),((880,11558,3,0),boxR05),((880,11558,4,0),boxR06),((880,11568,16,0),boxR07),((880,11672,1,0),boxR08),((880,11730,1,0),boxR09),((880,11752,9,0),boxR10),((880,11761,3,0),boxR11),((880,11761,8,0),boxR12),((880,11765,2,0),boxR13),((880,11765,6,0),boxR14),((880,11766,2,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit
theorem geometryR00LRLL : EfficientHigh.check ruleR00LRLL boxR00LRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLL boxR00LRLL).symm.trans geometryR00LRLL) hit
theorem geometryR00LRLR : EfficientHigh.check ruleR00LRLR boxR00LRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRLR boxR00LRLR).symm.trans geometryR00LRLR) hit
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LRL 7 hit with left | right
  · exact areaR00LRLL p w left
  · exact areaR00LRLR p w right
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (880,11507,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (880,11507,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (880,11528,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (880,11555,7,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit
theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit
theorem geometryR04LRRL : EfficientHigh.check ruleR04LRRL boxR04LRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRL boxR04LRRL).symm.trans geometryR04LRRL) hit
theorem geometryR04LRRR : EfficientHigh.check ruleR04LRRR boxR04LRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRR boxR04LRRR).symm.trans geometryR04LRRR) hit
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRR 8 hit with left | right
  · exact areaR04LRRL p w left
  · exact areaR04LRRR p w right
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (880,11555,19,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (880,11558,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (880,11558,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (880,11568,16,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : stationaryView.lookup (880,11672,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (880,11730,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (880,11752,9,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (880,11761,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (880,11761,8,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (880,11765,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit
theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : stationaryView.lookup (880,11765,6,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (880,11766,2,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0880B005
