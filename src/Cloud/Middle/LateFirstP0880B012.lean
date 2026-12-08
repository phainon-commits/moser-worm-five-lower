import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0880B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(19037877553598947,20397725950284586),(-11929905709235176,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10866677174231099),(8159090380113834,8839014578456653),(-4305441243766195,-2152720621883098)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨14228138021576448,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩,⟨⟨34489724256868352,[5, 0, 6, 2, 7, 11]⟩,.terminal⟩,⟨⟨18712766705732864,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨4626965053750272,[5, 0, 9, 2, 7, 10, 3]⟩,.terminal⟩] .done
def boxR02 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨2102320956793856,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨69955273081134080,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR03 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨28484276737569792,[5, 0, 9, 2, 7, 10, 11]⟩,.terminal⟩,⟨⟨43573317300358144,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done
def boxR04 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]
def boxR04L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]
def boxR04LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-11301783264886261,-11032693187150874),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨23735631548194048,[8, 5, 0, 6, 2, 7, 10, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15427040579005952,[7, 11, 1, 12, 0, 9, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14546071203276544,[5, 0, 9, 6, 2, 7, 10, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9847727444926208,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4400698824297216,[7, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4100424438227968,[1, 0, 6, 2, 7, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR04LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-11032693187150874,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨30508992567009792,[3, 11, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨41548601470918144,[6, 2, 7, 10, 11, 8, 5, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-11301783264886261,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨23735631548194048,[8, 5, 0, 6, 2, 7, 10, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15427040579005952,[7, 11, 1, 12, 0, 9, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14546071203276544,[5, 0, 9, 6, 2, 7, 10, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9847727444926208,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4400698824297216,[7, 11, 8, 12, 0, 9, 6, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4100424438227968,[1, 0, 6, 2, 7, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-11232766501316733,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-9460034395833244),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-7975364772307360,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4511102264061725),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done
def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-11214533047721376,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(-11214533047721376,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(5652774857663311,10878787173485113),(-10477064645571785,-8610882487532389),(10878787173485113,16318180760227669),(-16264540366649896,-12916323731298583),(9518938776799473,10878787173485113),(-4305441243766195,-1110436347162084)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨69328956808389120,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨2728637229538816,[0, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) (.branch (2,1) (.branch (0,0) .done .done) .done) .done))
def boxR10 : Box := [(71921417145622478,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-11604505864350880,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-9628897764581426),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR11 : Box := [(74869016208967662,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,12379916066049770),(12238635570170752,13598483966856391),(-9565305496691075,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9157426367943144),(8159090380113834,8499052479285243),(-2152720621883098,-1614540466412324)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done
def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-10447180199596435,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR13 : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]
def boxR13L : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def boxR13LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def boxR13LLL : Box := [(74279496396298625,74869016208967662),(346637649849393573,353711887601422013),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR13LLR : Box := [(74869016208967662,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def boxR13LLRL : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def boxR13LLRLL : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def boxR13LLRLLL : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def boxR13LLRLLLL : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def ruleR13LLRLLLL : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR13LLRLLLR : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def boxR13LLRLLLRL : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def ruleR13LLRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR13LLRLLLRR : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def ruleR13LLRLLLRR : FullHigh.Rule := .corner [⟨⟨58724656556365056,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨13332937481562880,[7, 10, 11, 3, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR13LLRLLR : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,9858900875970883),(-4305441243766195,-2152720621883098)]
def ruleR13LLRLLR : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR13LLRLR : Box := [(74869016208967662,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9858900875970883,10198862975142293),(-4305441243766195,-2152720621883098)]
def ruleR13LLRLR : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR13LLRR : Box := [(74869016208967662,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,11495636347046215),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def ruleR13LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR13LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(11495636347046215,12379916066049770),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(9518938776799473,10198862975142293),(-4305441243766195,-2152720621883098)]
def ruleR13LR : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR13R : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(10198862975142293,10878787173485113),(-4305441243766195,-2152720621883098)]
def ruleR13R : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR14 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7566874595161989,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6233659225664722),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7120670914449047,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6557697182021702),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨53214398198218240,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨18843195839709696,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13LLL,boxR13LLL),(ruleR13LLRLLLL,boxR13LLRLLLL),(ruleR13LLRLLLRL,boxR13LLRLLLRL),(ruleR13LLRLLLRR,boxR13LLRLLLRR),(ruleR13LLRLLR,boxR13LLRLLR),(ruleR13LLRLR,boxR13LLRLR),(ruleR13LLRR,boxR13LLRR),(ruleR13LR,boxR13LR),(ruleR13R,boxR13R),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((880,18027,0,0),boxR00),((880,20189,20,0),boxR01),((880,20190,24,0),boxR02),((880,20190,25,0),boxR03),((880,20232,0,0),boxR04),((880,20848,2,0),boxR05),((880,20849,2,0),boxR06),((880,20895,0,0),boxR07),((880,20897,0,0),boxR08),((880,20897,2,0),boxR09),((880,20970,0,0),boxR10),((880,21431,0,0),boxR11),((880,21980,2,0),boxR12),((880,22074,0,0),boxR13),((880,22074,4,0),boxR14),((880,22074,5,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 880 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (880,18027,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (880,20189,20,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (880,20190,24,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (880,20190,25,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (880,20232,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (880,20848,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (880,20849,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (880,20895,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (880,20897,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (880,20897,2,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (880,20970,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (880,21431,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (880,21980,2,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit
theorem geometryR13LLRLLLL : EfficientHigh.check ruleR13LLRLLLL boxR13LLRLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR13LLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRLLLL boxR13LLRLLLL).symm.trans geometryR13LLRLLLL) hit
theorem geometryR13LLRLLLRL : EfficientHigh.check ruleR13LLRLLLRL boxR13LLRLLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR13LLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRLLLRL boxR13LLRLLLRL).symm.trans geometryR13LLRLLLRL) hit
theorem geometryR13LLRLLLRR : EfficientHigh.check ruleR13LLRLLLRR boxR13LLRLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR13LLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRLLLRR boxR13LLRLLLRR).symm.trans geometryR13LLRLLLRR) hit
theorem areaR13LLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLRLLLR 5 hit with left | right
  · exact areaR13LLRLLLRL p w left
  · exact areaR13LLRLLLRR p w right
theorem areaR13LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLRLLL 3 hit with left | right
  · exact areaR13LLRLLLL p w left
  · exact areaR13LLRLLLR p w right
theorem geometryR13LLRLLR : EfficientHigh.check ruleR13LLRLLR boxR13LLRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR13LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRLLR boxR13LLRLLR).symm.trans geometryR13LLRLLR) hit
theorem areaR13LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLRLL 4 hit with left | right
  · exact areaR13LLRLLL p w left
  · exact areaR13LLRLLR p w right
theorem geometryR13LLRLR : EfficientHigh.check ruleR13LLRLR boxR13LLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR13LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRLR boxR13LLRLR).symm.trans geometryR13LLRLR) hit
theorem areaR13LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLRL 7 hit with left | right
  · exact areaR13LLRLL p w left
  · exact areaR13LLRLR p w right
theorem geometryR13LLRR : EfficientHigh.check ruleR13LLRR boxR13LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR13LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLRR boxR13LLRR).symm.trans geometryR13LLRR) hit
theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLR 1 hit with left | right
  · exact areaR13LLRL p w left
  · exact areaR13LLRR p w right
theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right
theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right
theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (880,22074,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (880,22074,4,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (880,22074,5,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0880B012
