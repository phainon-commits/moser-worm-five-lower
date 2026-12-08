import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0723B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def boxR00RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def boxR00RLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def boxR00RLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(0,4305441243766194)]
def boxR00RLRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(0,4305441243766194)]
def ruleR00RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done
def boxR00RLRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-2152720621883098,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(0,4305441243766194)]
def ruleR00RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 3, 4, 10]⟩,.terminal⟩] .done
def boxR00RLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR00RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 9, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done .done) .done)
def boxR00RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(0,4305441243766194)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(307729342213237151,308613621932240706),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR01RLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def boxR01RLRL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(0,4305441243766194)]
def boxR01RLRLL : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(0,2152720621883097)]
def ruleR01RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 3, 4, 10]⟩,.terminal⟩] (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)
def boxR01RLRLR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(2152720621883097,4305441243766194)]
def ruleR01RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01RLRR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-4305441243766195,-17080532090750),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(0,4305441243766194)]
def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR01RR : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-4305441243766195,-17080532090750),(-5439393586742557,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(0,4305441243766194)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,-642061985915553),(-5439393586742557,0),(-8610882487532389,-8072702332061615),(0,5439393586742556),(0,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def boxR03 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def boxR04 : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5381801554707744,-4843621399236970),(0,5439393586742556),(0,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) .done .done))) .done)) .done)
def boxR05 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]
def boxR05L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(0,4305441243766194)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (0,3) .done .done) .done))
def boxR05R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def boxR06 : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(0,2719696793371278),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(0,2719696793371278),(4305441243766194,8610882487532388)]
def boxR06L : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(0,2719696793371278),(4305441243766194,8610882487532388)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(212227132560853208,219301370312881648),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(0,2719696793371278),(4305441243766194,8610882487532388)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 10]⟩,.terminal⟩] .done
def boxR07 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-2343506793041378),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 9, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-1380497400977132),(0,2719696793371278),(0,4223971486795033)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR09L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR09R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR09RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR09RR : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-6297929555514973,0),(0,10878787173485113),(3229080932824645,4305441243766194)]
def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR10 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-7244563859334099,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR10L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-7244563859334099,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
def boxR10R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-7244563859334099,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR10RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-7244563859334099,0),(0,10878787173485113),(2152720621883097,3229080932824645)]
def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done
def boxR10RR : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-7244563859334099,0),(0,10878787173485113),(3229080932824645,4305441243766194)]
def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLL,boxR00RLL),(ruleR00RLRLL,boxR00RLRLL),(ruleR00RLRLR,boxR00RLRLR),(ruleR00RLRR,boxR00RLRR),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLRLL,boxR01RLRLL),(ruleR01RLRLR,boxR01RLRLR),(ruleR01RLRR,boxR01RLRR),(ruleR01RR,boxR01RR),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09RL,boxR09RL),(ruleR09RR,boxR09RR),(ruleR10L,boxR10L),(ruleR10RL,boxR10RL),(ruleR10RR,boxR10RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((723,275,0,0),boxR00),((723,275,1,0),boxR01),((723,275,2,0),boxR02),((723,286,0,0),boxR03),((723,286,1,0),boxR04),((723,286,3,0),boxR05),((723,326,0,0),boxR07),((723,616,1,0),boxR08),((723,712,4,0),boxR09),((723,712,6,0),boxR10)]
private def batchLook_tailAdaptiveView : List (Later.SourceId × Box) := [((723,301,0,0),boxR06)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart stationaryView 723 batchLook_stationaryView && CloudMiddle.checkLookupPart tailAdaptiveView 723 batchLook_tailAdaptiveView)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 723 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_tailAdaptiveView : CloudMiddle.checkLookupPart tailAdaptiveView 723 batchLook_tailAdaptiveView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit
theorem geometryR00RLRLL : EfficientHigh.check ruleR00RLRLL boxR00RLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLL boxR00RLRLL).symm.trans geometryR00RLRLL) hit
theorem geometryR00RLRLR : EfficientHigh.check ruleR00RLRLR boxR00RLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLR boxR00RLRLR).symm.trans geometryR00RLRLR) hit
theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRL 4 hit with left | right
  · exact areaR00RLRLL p w left
  · exact areaR00RLRLR p w right
theorem geometryR00RLRR : EfficientHigh.check ruleR00RLRR boxR00RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRR boxR00RLRR).symm.trans geometryR00RLRR) hit
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 7 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (723,275,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit
theorem geometryR01RLRLL : EfficientHigh.check ruleR01RLRLL boxR01RLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLL boxR01RLRLL).symm.trans geometryR01RLRLL) hit
theorem geometryR01RLRLR : EfficientHigh.check ruleR01RLRLR boxR01RLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLR boxR01RLRLR).symm.trans geometryR01RLRLR) hit
theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 8 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right
theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 7 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (723,275,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (723,275,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (723,286,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (723,286,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (723,286,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : tailAdaptiveView.lookup (723,301,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_tailAdaptiveView 0 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (723,326,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (723,616,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit
theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (723,712,4,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit
theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (723,712,6,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
end FifthStrict.CloudMiddle.LateFirstP0723B000
