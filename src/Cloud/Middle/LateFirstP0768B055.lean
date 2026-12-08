import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-7803612254326228,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8879972565267777),(-2039772595028460,-1359848396685640),(-2152720621883098,-1421005298041494)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨13953373190723328,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨28109320620051968,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29994900227152640,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩] .done
def boxR03 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def boxR03L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨39477143360674816,[10, 1, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 3 9 true (.side 8 true) (.cut 1 6 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5943731432299008,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6414976276928768,[6, 2, 7, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8566948326307072,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11654794641718272,[2, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done
def boxR03R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def boxR03RL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def boxR03RLL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10538825074313705),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def boxR03RLLL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10538825074313705),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1614540466412324)]
def ruleR03RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done
def boxR03RLLR : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10538825074313705),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-1614540466412324,-1076360310941549)]
def ruleR03RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨39477143360674816,[10, 1, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 3 9 true (.side 8 true) (.cut 1 6 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5943731432299008,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6414976276928768,[6, 2, 7, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8566948326307072,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11654794641718272,[2, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done
def boxR03RR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨39477143360674816,[10, 1, 11, 3, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 3 9 true (.side 8 true) (.cut 1 6 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5943731432299008,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6414976276928768,[6, 2, 7, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8566948326307072,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11654794641718272,[2, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done
def boxR04 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def boxR04L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7803612254326228),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def boxR04LL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7803612254326228),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def boxR04LLL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7938157293193922),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def boxR04LLLL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8072702332061615,-7938157293193922),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def ruleR04LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04LLLR : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7938157293193922),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def boxR04LLLRL : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7938157293193922),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def ruleR04LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04LLLRR : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7938157293193922),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def ruleR04LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7938157293193922,-7803612254326228),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04LR : Box := [(73689976583629588,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7803612254326228),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨58097365103115264,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4639747856499712,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨9320481078312960,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def boxR04R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7803612254326228,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3561656272923239,-2152720621883098)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨58097365103115264,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4639747856499712,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨9320481078312960,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7757991510676905,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR06 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8236848810704074,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7576457534593093,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR08 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7656476051620331,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR09 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7357210775517651,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR10 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7930328776033655,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done
def boxR11 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-7657244185572776,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,-366973473764478)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(-6982305922377418,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7790632159624204),(-4893429769963806,-2719696793371279),(-4305441243766195,-3225675490930413)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨10566272822493696,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨44591086205463296,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨16900235009970944,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done
def boxR14 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-7542211442450628,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR15 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-7412973985815783,-6458161865649292),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,-603717978400150)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03RLLL,boxR03RLLL),(ruleR03RLLR,boxR03RLLR),(ruleR03RLR,boxR03RLR),(ruleR03RR,boxR03RR),(ruleR04LLLL,boxR04LLLL),(ruleR04LLLRL,boxR04LLLRL),(ruleR04LLLRR,boxR04LLLRR),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,34769,0,0),boxR00),((768,34779,13,0),boxR01),((768,34794,2,0),boxR02),((768,34809,11,0),boxR03),((768,34815,9,0),boxR04),((768,34863,13,0),boxR05),((768,34864,11,0),boxR06),((768,34865,2,0),boxR07),((768,34865,3,0),boxR08),((768,34865,10,0),boxR09),((768,34865,15,0),boxR10),((768,34869,8,0),boxR11),((768,34870,18,0),boxR12),((768,34872,2,0),boxR13),((768,34872,5,0),boxR14),((768,34872,9,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,34769,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,34779,13,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,34794,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RLLL : EfficientHigh.check ruleR03RLLL boxR03RLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLL boxR03RLLL).symm.trans geometryR03RLLL) hit
theorem geometryR03RLLR : EfficientHigh.check ruleR03RLLR boxR03RLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLR boxR03RLLR).symm.trans geometryR03RLLR) hit
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 8 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (768,34809,11,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LLLL : EfficientHigh.check ruleR04LLLL boxR04LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLL boxR04LLLL).symm.trans geometryR04LLLL) hit
theorem geometryR04LLLRL : EfficientHigh.check ruleR04LLLRL boxR04LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRL boxR04LLLRL).symm.trans geometryR04LLLRL) hit
theorem geometryR04LLLRR : EfficientHigh.check ruleR04LLLRR boxR04LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRR boxR04LLLRR).symm.trans geometryR04LLLRR) hit
theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLR 5 hit with left | right
  · exact areaR04LLLRL p w left
  · exact areaR04LLLRR p w right
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 2 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (768,34815,9,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,34863,13,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,34864,11,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,34865,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,34865,3,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,34865,10,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,34865,15,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,34869,8,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,34870,18,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,34872,2,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,34872,5,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,34872,9,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B055
