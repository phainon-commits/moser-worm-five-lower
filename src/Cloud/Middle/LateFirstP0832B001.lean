import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0832B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨32982730448457216,[0, 9, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨39074863589470720,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR01 : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨29861773429514496,[2, 1, 11, 5, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨27117582802794752,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨15078237805618688,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8706789704044989),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done
def boxR03 : Box := [(69563337894946331,70742377520284405),(342658391113877575,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7669067215458535,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def boxR03L : Box := [(69563337894946331,70742377520284405),(342658391113877575,342879461043628464),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7669067215458535,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨31533615194614272,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨25560633446344192,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨13984410974262784,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨978934422706688,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩] .done
def boxR03R : Box := [(69563337894946331,70742377520284405),(342879461043628464,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7669067215458535,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def boxR03RL : Box := [(69563337894946331,70742377520284405),(342879461043628464,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7669067215458535,-7601794696024688),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done .done)))) .done)
def boxR03RR : Box := [(69563337894946331,70742377520284405),(342879461043628464,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7601794696024688,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def boxR03RRL : Box := [(69563337894946331,70742377520284405),(342879461043628464,342989996008503908),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7601794696024688,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨48667127224514304,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨23390466813413632,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done
def boxR03RRR : Box := [(69563337894946331,70742377520284405),(342989996008503908,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7601794696024688,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def boxR03RRRL : Box := [(69563337894946331,70742377520284405),(342989996008503908,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7601794696024688,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,-339962099171410),(-2152720621883098,-1614540466412324)]
def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done
def boxR03RRRR : Box := [(69563337894946331,70742377520284405),(342989996008503908,343100530973379353),(4421398595017775,5305678314021330),(1359848396685639,2039772595028458),(-7601794696024688,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-339962099171410,0),(-2152720621883098,-1614540466412324)]
def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨32703357449956864,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨20784219770105088,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨18350910609152256,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨219106208713728,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done
def boxR04 : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def boxR04L : Box := [(68384298269608258,68973818082277294),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(68973818082277294,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def boxR04RL : Box := [(68973818082277294,69563337894946331),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def boxR04RLL : Box := [(68973818082277294,69563337894946331),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-7265432098855454),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def boxR04RLLL : Box := [(68973818082277294,69563337894946331),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-7265432098855454),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04RLLR : Box := [(68973818082277294,69563337894946331),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-7265432098855454),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR04RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done
def boxR04RLR : Box := [(68973818082277294,69563337894946331),(343984810692382908,344426950551884685),(3537118876014220,7074237752028440),(0,679924198342819),(-7265432098855454,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR04RR : Box := [(68973818082277294,69563337894946331),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def boxR06L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨21242812926289408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨2440415571369216,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8130343172137984,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨40244022368131328,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done
def boxR06R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def boxR06RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3399620991714097,3739583090885507),(-8610882487532389,-7534522176590841),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def boxR06RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3399620991714097,3739583090885507),(-8610882487532389,-7534522176590841),(-1699810495857050,-1529829446271345),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨21242812926289408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨2440415571369216,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8130343172137984,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨40244022368131328,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done
def boxR06RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3399620991714097,3739583090885507),(-8610882487532389,-7534522176590841),(-1529829446271345,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def boxR06RLRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,8842797190035550),(3399620991714097,3739583090885507),(-8610882487532389,-7534522176590841),(-1529829446271345,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR06RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 2 .terminal)⟩] .done
def boxR06RLRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(8842797190035550,10611356628042660),(3399620991714097,3739583090885507),(-8610882487532389,-7534522176590841),(-1529829446271345,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR06RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done
def boxR06RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(3739583090885507,4079545190056917),(-8610882487532389,-7534522176590841),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨21242812926289408,[6, 2, 1, 3, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨2440415571369216,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8130343172137984,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨40244022368131328,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩] .done
def boxR07 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7269095867224312,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(69563337894946331,70152857707615368),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(0,679924198342819),(-7374360482898678,-6458161865649292),(-3739583090885509,-3399620991714099),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done
def boxR09 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 6, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done
def boxR10 : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR10L : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR10LL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-6996342021120067,-6727251943384680),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR10LR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-6727251943384680,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def boxR10LRL : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-6727251943384680,-6592706904516986),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR10LRR : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-6592706904516986,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨64027894498575104,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨377575544850176,[9, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨7652123994502656,[9, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩] .done
def boxR10R : Box := [(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[3, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR11 : Box := [(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(3399620991714097,3739583090885507),(-7080908813482978,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12 : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨48422997187988736,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨5877370295686400,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨17757226554252800,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RRL,boxR03RRL),(ruleR03RRRL,boxR03RRRL),(ruleR03RRRR,boxR03RRRR),(ruleR04L,boxR04L),(ruleR04RLLL,boxR04RLLL),(ruleR04RLLR,boxR04RLLR),(ruleR04RLR,boxR04RLR),(ruleR04RR,boxR04RR),(ruleR05,boxR05),(ruleR06L,boxR06L),(ruleR06RLL,boxR06RLL),(ruleR06RLRL,boxR06RLRL),(ruleR06RLRR,boxR06RLRR),(ruleR06RR,boxR06RR),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10LL,boxR10LL),(ruleR10LRL,boxR10LRL),(ruleR10LRR,boxR10LRR),(ruleR10R,boxR10R),(ruleR11,boxR11),(ruleR12,boxR12)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((832,3461,1,0),boxR00),((832,3509,1,0),boxR01),((832,3513,1,0),boxR02),((832,3565,0,0),boxR03),((832,3772,5,0),boxR04),((832,3924,5,0),boxR05),((832,4210,4,0),boxR06),((832,4313,8,0),boxR07),((832,4316,0,0),boxR08),((832,4379,1,0),boxR09),((832,4406,4,0),boxR10),((832,4417,7,0),boxR11),((832,4486,1,0),boxR12)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 832 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 832 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (832,3461,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (832,3509,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (832,3513,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit
theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit
theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 7 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (832,3565,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit
theorem geometryR04RLLR : EfficientHigh.check ruleR04RLLR boxR04RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLR boxR04RLLR).symm.trans geometryR04RLLR) hit
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 8 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right
theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (832,3772,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (832,3924,5,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit
theorem geometryR06RLRL : EfficientHigh.check ruleR06RLRL boxR06RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRL boxR06RLRL).symm.trans geometryR06RLRL) hit
theorem geometryR06RLRR : EfficientHigh.check ruleR06RLRR boxR06RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRR boxR06RLRR).symm.trans geometryR06RLRR) hit
theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 2 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (832,4210,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (832,4313,8,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (832,4316,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (832,4379,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit
theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit
theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (832,4406,4,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (832,4417,7,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (832,4486,1,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
end FifthStrict.CloudMiddle.LateFirstP0832B001
