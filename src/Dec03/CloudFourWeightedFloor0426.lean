import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0426
def c5296 : Cut := ⟨5296,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8911227906969696),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5296 : AnnotatedLeaf := [⟨⟨21623568551107515,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7970641252902985,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36580845162810499,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5882539071106934,[6, 2, 7, 10, 1, 5, 4, 0]⟩,.terminal⟩]
def t5296 : CornerProof.Search := .done
def c5299 : Cut := ⟨5299,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8931543104456809),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5299 : AnnotatedLeaf := [⟨⟨7720824203672140,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42107438598459708,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19725980162764283,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2503351073031803,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t5299 : CornerProof.Search := .done
def c5300 : Cut := ⟨5300,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-8917084027637159),(-5439393586742557,-2719696793371279),(-2152720621883098,-271471941506310)]⟩
def f5300 : AnnotatedLeaf := [⟨⟨4413500973513292,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11458959972745400,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32239534945768917,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23945598145900325,[2, 7, 10, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t5300 : CornerProof.Search := .done
def c5303 : Cut := ⟨5303,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5303 : AnnotatedLeaf := [⟨⟨9827748972124654,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27278685109183186,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7013421105045514,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27937738851574581,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5303 : CornerProof.Search := .done
def c5305 : Cut := ⟨5305,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5305 : AnnotatedLeaf := [⟨⟨1606056115453864,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4271305179298519,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19704076796200497,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46476155946975054,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5305 : CornerProof.Search := .done
def c5307 : Cut := ⟨5307,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5307 : AnnotatedLeaf := [⟨⟨9827748972124654,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27278685109183186,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7013421105045514,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27937738851574581,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5307 : CornerProof.Search := .done
def c5310 : Cut := ⟨5310,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8911227906969696),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5310 : AnnotatedLeaf := [⟨⟨21623568551107515,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7970641252902985,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36580845162810499,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5882539071106934,[6, 2, 7, 10, 1, 5, 4, 0]⟩,.terminal⟩]
def t5310 : CornerProof.Search := .done
def c5315 : Cut := ⟨5315,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9122856016627508),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5315 : AnnotatedLeaf := [⟨⟨7720824203672140,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42107438598459708,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19725980162764283,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2503351073031803,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t5315 : CornerProof.Search := .done
def c5318 : Cut := ⟨5318,[(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9418152720738551,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9900802772227905),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5318 : AnnotatedLeaf := [⟨⟨27256415737024449,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3809082955587063,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27585778965753614,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13406316379562809,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5318 : CornerProof.Search := .done
def c5320 : Cut := ⟨5320,[(73100456770960552,75458536021636699),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9418152720738551,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10036040464718288),(-4079545190056918,-2719696793371279),(-4185298896650817,-2152720621883098)]⟩
def f5320 : AnnotatedLeaf := [⟨⟨27256415737024449,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3809082955587063,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27585778965753614,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13406316379562809,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5320 : CornerProof.Search := .done
def c5321 : Cut := ⟨5321,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5321 : AnnotatedLeaf := [⟨⟨16024465864420949,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨12793165917987905,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25413509118608027,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17826453136911053,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5321 : CornerProof.Search := .done
def c5328 : Cut := ⟨5328,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5328 : AnnotatedLeaf := [⟨⟨7033725356791754,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10241105856941501,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23476173112875127,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31306589711319552,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5328 : CornerProof.Search := .done
def c5329 : Cut := ⟨5329,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5329 : AnnotatedLeaf := [⟨⟨8503981155667044,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28460225971865544,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11256923161199601,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23836463749195746,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5329 : CornerProof.Search := .done
def c5336 : Cut := ⟨5336,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5336 : AnnotatedLeaf := [⟨⟨24990291089817243,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6636835875825737,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3143653268385762,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37286813803899192,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5336 : CornerProof.Search := .done
def c5345 : Cut := ⟨5345,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5345 : AnnotatedLeaf := [⟨⟨270584119890169,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8600946393832904,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31744494230696770,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31441569293508091,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t5345 : CornerProof.Search := .done
def c5361 : Cut := ⟨5361,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5361 : AnnotatedLeaf := [⟨⟨18396970525197605,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13683080676803910,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨37330212112505815,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2647330723420604,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5361 : CornerProof.Search := .done
def c5370 : Cut := ⟨5370,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5370 : AnnotatedLeaf := [⟨⟨3374866131074790,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24371126077296714,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13040552982015562,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨31271048847540868,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5370 : CornerProof.Search := .done
def c5371 : Cut := ⟨5371,[(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(0,1768559438007110),(-8159090380113836,-7479166181771017),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-640675597806263)]⟩
def f5371 : AnnotatedLeaf := [⟨⟨11844416723783766,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7561311893017448,[12, 0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18176013100442732,[12, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34475852320683988,[12, 0, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t5371 : CornerProof.Search := .done
def cuts : List Cut := [c5296,c5299,c5300,c5303,c5305,c5307,c5310,c5315,c5318,c5320,c5321,c5328,c5329,c5336,c5345,c5361,c5370,c5371]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5296,t5296,c5296.box),(f5299,t5299,c5299.box),(f5300,t5300,c5300.box),(f5303,t5303,c5303.box),(f5305,t5305,c5305.box),(f5307,t5307,c5307.box),(f5310,t5310,c5310.box),(f5315,t5315,c5315.box),(f5318,t5318,c5318.box),(f5320,t5320,c5320.box),(f5321,t5321,c5321.box),(f5328,t5328,c5328.box),(f5329,t5329,c5329.box),(f5336,t5336,c5336.box),(f5345,t5345,c5345.box),(f5361,t5361,c5361.box),(f5370,t5370,c5370.box),(f5371,t5371,c5371.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5296 : FifthStrict.CornerKernel.rawCheck f5296 t5296 c5296.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5296 : StrictCut c5296 := physical c5296 f5296 t5296 check5296
theorem check5299 : FifthStrict.CornerKernel.rawCheck f5299 t5299 c5299.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5299 : StrictCut c5299 := physical c5299 f5299 t5299 check5299
theorem check5300 : FifthStrict.CornerKernel.rawCheck f5300 t5300 c5300.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5300 : StrictCut c5300 := physical c5300 f5300 t5300 check5300
theorem check5303 : FifthStrict.CornerKernel.rawCheck f5303 t5303 c5303.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5303 : StrictCut c5303 := physical c5303 f5303 t5303 check5303
theorem check5305 : FifthStrict.CornerKernel.rawCheck f5305 t5305 c5305.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5305 : StrictCut c5305 := physical c5305 f5305 t5305 check5305
theorem check5307 : FifthStrict.CornerKernel.rawCheck f5307 t5307 c5307.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5307 : StrictCut c5307 := physical c5307 f5307 t5307 check5307
theorem check5310 : FifthStrict.CornerKernel.rawCheck f5310 t5310 c5310.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5310 : StrictCut c5310 := physical c5310 f5310 t5310 check5310
theorem check5315 : FifthStrict.CornerKernel.rawCheck f5315 t5315 c5315.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5315 : StrictCut c5315 := physical c5315 f5315 t5315 check5315
theorem check5318 : FifthStrict.CornerKernel.rawCheck f5318 t5318 c5318.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5318 : StrictCut c5318 := physical c5318 f5318 t5318 check5318
theorem check5320 : FifthStrict.CornerKernel.rawCheck f5320 t5320 c5320.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5320 : StrictCut c5320 := physical c5320 f5320 t5320 check5320
theorem check5321 : FifthStrict.CornerKernel.rawCheck f5321 t5321 c5321.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5321 : StrictCut c5321 := physical c5321 f5321 t5321 check5321
theorem check5328 : FifthStrict.CornerKernel.rawCheck f5328 t5328 c5328.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5328 : StrictCut c5328 := physical c5328 f5328 t5328 check5328
theorem check5329 : FifthStrict.CornerKernel.rawCheck f5329 t5329 c5329.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5329 : StrictCut c5329 := physical c5329 f5329 t5329 check5329
theorem check5336 : FifthStrict.CornerKernel.rawCheck f5336 t5336 c5336.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5336 : StrictCut c5336 := physical c5336 f5336 t5336 check5336
theorem check5345 : FifthStrict.CornerKernel.rawCheck f5345 t5345 c5345.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5345 : StrictCut c5345 := physical c5345 f5345 t5345 check5345
theorem check5361 : FifthStrict.CornerKernel.rawCheck f5361 t5361 c5361.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5361 : StrictCut c5361 := physical c5361 f5361 t5361 check5361
theorem check5370 : FifthStrict.CornerKernel.rawCheck f5370 t5370 c5370.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5370 : StrictCut c5370 := physical c5370 f5370 t5370 check5370
theorem check5371 : FifthStrict.CornerKernel.rawCheck f5371 t5371 c5371.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5371 : StrictCut c5371 := physical c5371 f5371 t5371 check5371
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5296
  · exact area5299
  · exact area5300
  · exact area5303
  · exact area5305
  · exact area5307
  · exact area5310
  · exact area5315
  · exact area5318
  · exact area5320
  · exact area5321
  · exact area5328
  · exact area5329
  · exact area5336
  · exact area5345
  · exact area5361
  · exact area5370
  · exact area5371
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0426
