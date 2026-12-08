import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0753B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5559965397118400,10878787173485113),(-11488489535070114,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5317967893877364),(-8610882487532389,-4305441243766195)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def boxR01L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR01R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-15069044353181680,-13992684042240132),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (0,0) .done .done)))) .done) .done)
def boxR01RR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done)
def boxR01RRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RRLLRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR01RRLLRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR01RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRLLRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR01RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRLLRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 10]⟩,.terminal⟩] .done
def boxR01RRLLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)
def boxR01RRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRLRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLRRL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,0)]
def boxR01RRLRRLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def boxR01RRLRRLLL : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR01RRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRLRRLLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR01RRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01RRLRRLR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-2152720621883098,0)]
def ruleR01RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 10]⟩,.terminal⟩] .done
def boxR01RRLRRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RRR : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done
def boxR02 : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def boxR02L : Box := [(66026219018932111,75458536021636699),(307729342213237151,308613621932240706),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR02R : Box := [(66026219018932111,75458536021636699),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done .done)))) .done) .done)
def boxR03 : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5546850915003497)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 8, 3, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done))
def boxR04 : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(212227132560853208,215764251436867428),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-16138796982749951,-12916323731298583),(0,2719696793371278),(-8610882487532389,-5920494760248067)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 1, 4, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR05 : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(13598483966856391,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-15658955375988223,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR06 : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(223722768907899423,224607048626902978),(10878787173485113,13598483966856391),(-11301361727961138,-10763603109415486),(5439393586742556,8159090380113834),(-14943689359713599,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3767261088295421)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(14768956179355086,16318180760227669),(-11000949294961374,-10763603109415486),(10878787173485113,12511590637106349),(-15910996266686266,-14668420703577429),(0,2719696793371278),(-4305441243766195,-3767261088295421)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 8, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(14691550470687663,16318180760227669),(-11647615040560011,-10763603109415486),(10878787173485113,12528083899805691),(-14772587161518658,-13632424174512166),(0,2719696793371278),(-4305441243766195,-3454007992038097)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(14728446841138844,16318180760227669),(-11458165537771133,-10763603109415486),(10878787173485113,12670594365262322),(-12771671714147145,-11060226033544794),(0,2719696793371278),(-4305441243766195,-3380280823546310)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11439114230483445,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def boxR10L : Box := [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-3767261088295421),(10878787173485113,16318180760227669),(-11439114230483445,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 9, 3, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def boxR10R : Box := [(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-3767261088295421,-3229080932824647),(10878787173485113,16318180760227669),(-11439114230483445,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRLLL,boxR01RRLLL),(ruleR01RRLLRLLL,boxR01RRLLRLLL),(ruleR01RRLLRLLR,boxR01RRLLRLLR),(ruleR01RRLLRLR,boxR01RRLLRLR),(ruleR01RRLLRR,boxR01RRLLRR),(ruleR01RRLRL,boxR01RRLRL),(ruleR01RRLRRLLL,boxR01RRLRRLLL),(ruleR01RRLRRLLR,boxR01RRLRRLLR),(ruleR01RRLRRLR,boxR01RRLRRLR),(ruleR01RRLRRR,boxR01RRLRRR),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10L,boxR10L),(ruleR10R,boxR10R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((753,422,1,0),boxR00),((753,426,4,0),boxR01),((753,426,6,0),boxR02),((753,1172,5,0),boxR03),((753,1172,6,0),boxR04),((753,1280,0,0),boxR05),((753,1290,0,0),boxR06),((753,1318,0,0),boxR07),((753,1318,1,0),boxR08),((753,1318,2,0),boxR09),((753,1798,1,0),boxR10)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 753 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 753 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (753,422,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRLLL : EfficientHigh.check ruleR01RRLLL boxR01RRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLL boxR01RRLLL).symm.trans geometryR01RRLLL) hit
theorem geometryR01RRLLRLLL : EfficientHigh.check ruleR01RRLLRLLL boxR01RRLLRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRLLL boxR01RRLLRLLL).symm.trans geometryR01RRLLRLLL) hit
theorem geometryR01RRLLRLLR : EfficientHigh.check ruleR01RRLLRLLR boxR01RRLLRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRLLR boxR01RRLLRLLR).symm.trans geometryR01RRLLRLLR) hit
theorem areaR01RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRLL 4 hit with left | right
  · exact areaR01RRLLRLLL p w left
  · exact areaR01RRLLRLLR p w right
theorem geometryR01RRLLRLR : EfficientHigh.check ruleR01RRLLRLR boxR01RRLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRLR boxR01RRLLRLR).symm.trans geometryR01RRLLRLR) hit
theorem areaR01RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRL 8 hit with left | right
  · exact areaR01RRLLRLL p w left
  · exact areaR01RRLLRLR p w right
theorem geometryR01RRLLRR : EfficientHigh.check ruleR01RRLLRR boxR01RRLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRR boxR01RRLLRR).symm.trans geometryR01RRLLRR) hit
theorem areaR01RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLR 7 hit with left | right
  · exact areaR01RRLLRL p w left
  · exact areaR01RRLLRR p w right
theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLL 5 hit with left | right
  · exact areaR01RRLLL p w left
  · exact areaR01RRLLR p w right
theorem geometryR01RRLRL : EfficientHigh.check ruleR01RRLRL boxR01RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRL boxR01RRLRL).symm.trans geometryR01RRLRL) hit
theorem geometryR01RRLRRLLL : EfficientHigh.check ruleR01RRLRRLLL boxR01RRLRRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLLL boxR01RRLRRLLL).symm.trans geometryR01RRLRRLLL) hit
theorem geometryR01RRLRRLLR : EfficientHigh.check ruleR01RRLRRLLR boxR01RRLRRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLLR boxR01RRLRRLLR).symm.trans geometryR01RRLRRLLR) hit
theorem areaR01RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRLL 4 hit with left | right
  · exact areaR01RRLRRLLL p w left
  · exact areaR01RRLRRLLR p w right
theorem geometryR01RRLRRLR : EfficientHigh.check ruleR01RRLRRLR boxR01RRLRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRLR boxR01RRLRRLR).symm.trans geometryR01RRLRRLR) hit
theorem areaR01RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRRL 8 hit with left | right
  · exact areaR01RRLRRLL p w left
  · exact areaR01RRLRRLR p w right
theorem geometryR01RRLRRR : EfficientHigh.check ruleR01RRLRRR boxR01RRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR01RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLRRR boxR01RRLRRR).symm.trans geometryR01RRLRRR) hit
theorem areaR01RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLRR 7 hit with left | right
  · exact areaR01RRLRRL p w left
  · exact areaR01RRLRRR p w right
theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLR 5 hit with left | right
  · exact areaR01RRLRL p w left
  · exact areaR01RRLRR p w right
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 3 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (753,426,4,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (753,426,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (753,1172,5,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (753,1172,6,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (753,1280,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (753,1290,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (753,1318,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (753,1318,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (753,1318,2,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (753,1798,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
end FifthStrict.CloudMiddle.LateFirstP0753B001
