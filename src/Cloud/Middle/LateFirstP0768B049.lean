import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨53739986273963520,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12503479553154304,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨5814128210810112,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-385580185696952)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-274537271556684)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR04 : Box := [(72510936958291515,73100456770960552),(347521929568397128,347964069427898905),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-439846039190975)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨28705264496306944,[2, 1, 11, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨27850970741105152,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15501358800515840,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11556919749824172),(-8311310246079107,-8072702332061615),(-11745660926463658,-10878787173485114),(-9604439255437133,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,-706182435970203)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done
def boxR07 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨59260046253853952,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨5464980884427520,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨7332566899646464,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)
def boxR08 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2538139398569404)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR09 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2983630429677311)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR10 : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2826088029528427)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR11 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-7265432098855454,-6996342021120067),(-18697915454427540,-18357953355256130),(-8341792409797002,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨35348455550783488,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨26511632173270784,[6, 2, 10, 1, 11, 8, 5, 4]⟩,.terminal⟩,⟨⟨10197506313873664,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))))) .done)
def boxR12 : Box := [(67205258644270184,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def boxR12L : Box := [(67205258644270184,67794778456939221),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨60773775340619776,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨11283818697308160,[4, 6, 2, 1, 8]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))
def boxR12R : Box := [(67794778456939221,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def boxR12RL : Box := [(67794778456939221,68089538363273739),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12RL : FullHigh.Rule := .corner [⟨⟨57599604930451200,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨14457989107476736,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩] .done
def boxR12RR : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def boxR12RRL : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6727251943384680,-6592706904516986),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12RRR : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def boxR12RRRL : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19717801751941769),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def boxR12RRRLL : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19717801751941769),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7669067215458535),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def boxR12RRRLLL : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-20057763851113179),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7669067215458535),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12RRRLLR : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20057763851113179,-19717801751941769),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7669067215458535),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done
def boxR12RRRLR : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-20397725950284588,-19717801751941769),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7669067215458535,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done
def boxR12RRRR : Box := [(68089538363273739,68384298269608258),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-19717801751941769,-19037877553598949),(-6592706904516986,-6458161865649292),(-18442943880048983,-18357953355256130),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]
def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done
def boxR13 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def boxR13L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-5439393586742557,-4759469388399738),(-1076360310941549,0)]
def ruleR13L : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-1076360310941549,0)]
def boxR13RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-4759469388399738,-4419507289228328),(-1076360310941549,0)]
def ruleR13RL : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def boxR13RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def boxR13RRLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def ruleR13RRLL : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13RRLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def boxR13RRLRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def ruleR13RRLRL : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13RRLRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def boxR13RRLRRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def ruleR13RRLRRL : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13RRLRRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def boxR13RRLRRRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4249526239642623),(-1076360310941549,0)]
def ruleR13RRLRRRL : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR13RRLRRRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-4249526239642623,-4079545190056918),(-1076360310941549,0)]
def boxR13RRLRRRRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,1768559438007110),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-4249526239642623,-4079545190056918),(-1076360310941549,0)]
def ruleR13RRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done
def boxR13RRLRRRRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-4249526239642623,-4079545190056918),(-1076360310941549,0)]
def ruleR13RRLRRRRR : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)
def boxR13RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]
def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨16012091600350720,[6, 2, 7, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15043202586706432,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14265320752503808,[0, 6, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12613355550311680,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7362282590109696,[6, 2, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6761340957945600,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-4663640984880615,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-5088298003824335),(-5439393586742557,-4079545190056918),(-1672922970253733,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨12601456994713344,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨3519751811028224,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨38334443459868416,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨3239725749930496,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨14362216022387456,[4, 6, 2, 1, 3]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-4663640984880615,-4305441243766195),(-20397725950284588,-19037877553598949),(-6458161865649292,-5088298003824335),(-4079545190056918,-2719696793371279),(-1083162547818729,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨12601456994713344,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨3519751811028224,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨38334443459868416,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨3239725749930496,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨14362216022387456,[4, 6, 2, 1, 3]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12L,boxR12L),(ruleR12RL,boxR12RL),(ruleR12RRL,boxR12RRL),(ruleR12RRRLLL,boxR12RRRLLL),(ruleR12RRRLLR,boxR12RRRLLR),(ruleR12RRRLR,boxR12RRRLR),(ruleR12RRRR,boxR12RRRR),(ruleR13L,boxR13L),(ruleR13RL,boxR13RL),(ruleR13RRLL,boxR13RRLL),(ruleR13RRLRL,boxR13RRLRL),(ruleR13RRLRRL,boxR13RRLRRL),(ruleR13RRLRRRL,boxR13RRLRRRL),(ruleR13RRLRRRRL,boxR13RRLRRRRL),(ruleR13RRLRRRRR,boxR13RRLRRRRR),(ruleR13RRR,boxR13RRR),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,30577,4,0),boxR00),((768,30595,2,0),boxR01),((768,30595,3,0),boxR02),((768,30595,12,0),boxR03),((768,30597,0,0),boxR04),((768,30600,29,0),boxR05),((768,30604,4,0),boxR06),((768,30619,13,0),boxR07),((768,30632,18,0),boxR08),((768,30633,11,0),boxR09),((768,30635,15,0),boxR10),((768,30869,11,0),boxR11),((768,30892,0,0),boxR12),((768,30901,1,0),boxR13),((768,30943,6,0),boxR14),((768,30943,7,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,30577,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,30595,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,30595,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (768,30595,12,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (768,30597,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,30600,29,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,30604,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,30619,13,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,30632,18,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,30633,11,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,30635,15,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,30869,11,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit
theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit
theorem geometryR12RRRLLL : EfficientHigh.check ruleR12RRRLLL boxR12RRRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR12RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLLL boxR12RRRLLL).symm.trans geometryR12RRRLLL) hit
theorem geometryR12RRRLLR : EfficientHigh.check ruleR12RRRLLR boxR12RRRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR12RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLLR boxR12RRRLLR).symm.trans geometryR12RRRLLR) hit
theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLL 3 hit with left | right
  · exact areaR12RRRLLL p w left
  · exact areaR12RRRLLR p w right
theorem geometryR12RRRLR : EfficientHigh.check ruleR12RRRLR boxR12RRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLR boxR12RRRLR).symm.trans geometryR12RRRLR) hit
theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 6 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right
theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit
theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 3 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right
theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (768,30892,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit
theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit
theorem geometryR13RRLL : EfficientHigh.check ruleR13RRLL boxR13RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLL boxR13RRLL).symm.trans geometryR13RRLL) hit
theorem geometryR13RRLRL : EfficientHigh.check ruleR13RRLRL boxR13RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR13RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRL boxR13RRLRL).symm.trans geometryR13RRLRL) hit
theorem geometryR13RRLRRL : EfficientHigh.check ruleR13RRLRRL boxR13RRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR13RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRRL boxR13RRLRRL).symm.trans geometryR13RRLRRL) hit
theorem geometryR13RRLRRRL : EfficientHigh.check ruleR13RRLRRRL boxR13RRLRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR13RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRRRL boxR13RRLRRRL).symm.trans geometryR13RRLRRRL) hit
theorem geometryR13RRLRRRRL : EfficientHigh.check ruleR13RRLRRRRL boxR13RRLRRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13RRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRRRRL boxR13RRLRRRRL).symm.trans geometryR13RRLRRRRL) hit
theorem geometryR13RRLRRRRR : EfficientHigh.check ruleR13RRLRRRRR boxR13RRLRRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR13RRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRRRRR boxR13RRLRRRRR).symm.trans geometryR13RRLRRRRR) hit
theorem areaR13RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLRRRR 2 hit with left | right
  · exact areaR13RRLRRRRL p w left
  · exact areaR13RRLRRRRR p w right
theorem areaR13RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLRRR 7 hit with left | right
  · exact areaR13RRLRRRL p w left
  · exact areaR13RRLRRRR p w right
theorem areaR13RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLRR 5 hit with left | right
  · exact areaR13RRLRRL p w left
  · exact areaR13RRLRRR p w right
theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLR 1 hit with left | right
  · exact areaR13RRLRL p w left
  · exact areaR13RRLRR p w right
theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 0 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right
theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit
theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (768,30901,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,30943,6,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,30943,7,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B049
