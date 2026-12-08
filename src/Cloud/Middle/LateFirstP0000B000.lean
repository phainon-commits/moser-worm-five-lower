import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(1768559438007110,3537118876014220),(-23117422743655867,-21757574346970227),(-9071785917429068,-8610882487532389),(-21243413869896056,-19037877553598949),(-11918947190333888,-10907724782674804),(-6799241983428197,-5439393586742557),(-1076360310941549,-538180155470775)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14066757087183300,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨34117242652699392,[4, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨37940351385228544,[6, 1, 11, 4, 9, 5]⟩,.terminal⟩] .done
def boxR02 : Box := [(68384298269608258,70742377520284405),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8655347787661312),(-21757574346970227,-19037877553598949),(-15468010678123058,-12916323731298583),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(66026219018932111,68384298269608258),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14212401337404641,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14592996578746050,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(73100456770960552,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,17685594380071100),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-15144568638068773,-12916323731298583),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14164711459942519,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨2207422097136384,[9, 5, 6, 1, 4]⟩,.terminal⟩,⟨⟨60821103028103424,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨6381602259808768,[9, 2, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨2647466652879360,[9, 5, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))))
def boxR07 : Box := [(64847179393594037,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12137853116989530,-10763603109415486),(-6119317785085377,-5439393586742557),(-2421810699618486,-2152720621883098)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6266800674890588,-4305441243766195),(-19037877553598949,-16318180760227671),(-9245560011210935,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-17731774934722363),(-6458161865649292,-5867314094120255),(-21054927777139465,-19037877553598949),(-10322725205477887,-9572231672630000),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨54870290396944640,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨17187303640983296,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done
def boxR10 : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR10L : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-9518938776799475,-8839014578456656),(-4305441243766195,-2152720621883098)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨13601763154756608,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨8465726549687040,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨49990104333484288,[9, 2, 1, 0, 12]⟩,.terminal⟩] .done
def boxR10R : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR10RL : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-8839014578456656,-8499052479285246),(-4305441243766195,-2152720621883098)]
def ruleR10RL : FullHigh.Rule := .corner [⟨⟨13601763154756608,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨8465726549687040,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨49990104333484288,[9, 2, 1, 0, 12]⟩,.terminal⟩] .done
def boxR10RR : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR10RRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR10RRLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-11301783264886261,-10763603109415486),(-21347947821566878,-18833064290897275),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR10RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR10RRLR : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-11301783264886261,-10763603109415486),(-18833064290897275,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR10RRLRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-11301783264886261,-11032693187150874),(-18833064290897275,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR10RRLRL : FullHigh.Rule := .corner [⟨⟨13601763154756608,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨8465726549687040,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨49990104333484288,[9, 2, 1, 0, 12]⟩,.terminal⟩] .done
def boxR10RRLRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-20397725950284588),(-11032693187150874,-10763603109415486),(-18833064290897275,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR10RRLRRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-11032693187150874,-10763603109415486),(-18833064290897275,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR10RRLRRL : FullHigh.Rule := .corner [⟨⟨13601763154756608,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨8465726549687040,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨49990104333484288,[9, 2, 1, 0, 12]⟩,.terminal⟩] .done
def boxR10RRLRRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-11032693187150874,-10763603109415486),(-18833064290897275,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR10RRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 7, 12, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR10RRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-21347947821566878,-16318180760227671),(-15304908314018208,-12916323731298583),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨13601763154756608,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨8465726549687040,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨49990104333484288,[9, 2, 1, 0, 12]⟩,.terminal⟩] .done
def boxR11 : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR11L : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098)]
def ruleR11L : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done
def boxR11R : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR11RL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-9518938776799475,-8839014578456656),(-4305441243766195,-2152720621883098)]
def ruleR11RL : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done
def boxR11RR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR11RRL : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def boxR11RRLL : Box := [(70742377520284405,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨13697919982264832,[9, 5, 2, 1, 12]⟩,.terminal⟩,⟨⟨58359674055663104,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done
def boxR11RRLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 7, 12]⟩,.terminal⟩] .done
def boxR11RRR : Box := [(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11124201647835429,-8610882487532389),(-21757574346970227,-16318180760227671),(-15351696030402975,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2152720621883098)]
def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨41699306458231808,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨30358287579696128,[9, 2, 1, 3, 12]⟩,.terminal⟩] .done
def boxR12 : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5402593052891446),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-5284427245580529),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨51400365285932800,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨1988245850846720,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨8719280159945728,[9, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨9949702741202688,[4, 9, 5, 2, 6, 1]⟩,.terminal⟩] .done
def boxR14 : Box := [(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-11356672416568711,-8784575156232992),(-9518938776799475,-8159090380113836),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(70152857707615368,70742377520284405),(28296951008113761,31834069884127981),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-10763603109415486,-9509065985696352),(-19037877553598949,-17678029156913310),(-14489924675658257,-12916323731298583),(-5779355685913967,-5439393586742557),(-4574531321501583,-4305441243766195)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 10, 1, 7]⟩,(.rotate 1 .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10L,boxR10L),(ruleR10RL,boxR10RL),(ruleR10RRLL,boxR10RRLL),(ruleR10RRLRL,boxR10RRLRL),(ruleR10RRLRRL,boxR10RRLRRL),(ruleR10RRLRRR,boxR10RRLRRR),(ruleR10RRR,boxR10RRR),(ruleR11L,boxR11L),(ruleR11RL,boxR11RL),(ruleR11RRLL,boxR11RRLL),(ruleR11RRLR,boxR11RRLR),(ruleR11RRR,boxR11RRR),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((0,238,0,0),boxR00),((0,246,1,0),boxR01),((0,823,1,0),boxR02),((0,991,1,0),boxR03),((0,1203,0,0),boxR04),((0,1203,1,0),boxR05),((0,1443,1,0),boxR06),((0,1510,0,0),boxR07),((0,1514,0,0),boxR08),((0,1514,1,0),boxR09),((0,2061,1,0),boxR10),((0,2075,2,0),boxR11),((0,2102,0,0),boxR12),((0,2102,1,0),boxR13),((0,2163,0,0),boxR14),((0,2591,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 0 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (0,238,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (0,246,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (0,823,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (0,991,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (0,1203,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (0,1203,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (0,1443,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (0,1510,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (0,1514,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (0,1514,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit
theorem geometryR10RRLL : EfficientHigh.check ruleR10RRLL boxR10RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLL boxR10RRLL).symm.trans geometryR10RRLL) hit
theorem geometryR10RRLRL : EfficientHigh.check ruleR10RRLRL boxR10RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR10RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRL boxR10RRLRL).symm.trans geometryR10RRLRL) hit
theorem geometryR10RRLRRL : EfficientHigh.check ruleR10RRLRRL boxR10RRLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR10RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRL boxR10RRLRRL).symm.trans geometryR10RRLRRL) hit
theorem geometryR10RRLRRR : EfficientHigh.check ruleR10RRLRRR boxR10RRLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR10RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLRRR boxR10RRLRRR).symm.trans geometryR10RRLRRR) hit
theorem areaR10RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLRR 2 hit with left | right
  · exact areaR10RRLRRL p w left
  · exact areaR10RRLRRR p w right
theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLR 4 hit with left | right
  · exact areaR10RRLRL p w left
  · exact areaR10RRLRR p w right
theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 5 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right
theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit
theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (0,2061,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit
theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit
theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit
theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit
theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 1 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right
theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit
theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (0,2075,2,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (0,2102,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (0,2102,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (0,2163,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (0,2591,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0000B000
