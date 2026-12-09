import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0461
def c10298 : Cut := ⟨10298,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f10298 : AnnotatedLeaf := [⟨⟨10232851803659645,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7251304126680406,[6, 2, 1, 11, 8, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨4851655316569039,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨49721782791018845,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10298 : CornerProof.Search := .done
def c10327 : Cut := ⟨10327,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f10327 : AnnotatedLeaf := [⟨⟨23565411903462676,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨2329343512645253,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40039823543570145,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6123015078249860,[6, 2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10327 : CornerProof.Search := .done
def c10334 : Cut := ⟨10334,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8341792409797002),(-13598483966856393,-12918559768513574),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f10334 : AnnotatedLeaf := [⟨⟨13885905208284651,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12325892236490303,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5444022278353176,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40401774314799804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10334 : CornerProof.Search := .done
def c10336 : Cut := ⟨10336,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f10336 : AnnotatedLeaf := [⟨⟨13885905208284651,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12325892236490303,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5444022278353176,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40401774314799804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10336 : CornerProof.Search := .done
def c10337 : Cut := ⟨10337,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10337 : AnnotatedLeaf := [⟨⟨13885905208284651,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12325892236490303,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5444022278353176,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40401774314799804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10337 : CornerProof.Search := .done
def c10338 : Cut := ⟨10338,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10338 : AnnotatedLeaf := [⟨⟨13885905208284651,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12325892236490303,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5444022278353176,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40401774314799804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10338 : CornerProof.Search := .done
def c10392 : Cut := ⟨10392,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f10392 : AnnotatedLeaf := [⟨⟨5017969143524971,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨4385083692210148,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7175698632884832,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨55478842569307983,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t10392 : CornerProof.Search := .done
def c10410 : Cut := ⟨10410,[(70742377520284405,71921417145622478),(344648020481635574,344869090411386463),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10410 : AnnotatedLeaf := [⟨⟨10038670999246237,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨7330733572876384,[12, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨7412988469392183,[12, 0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨47275200996413130,[12, 0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t10410 : CornerProof.Search := .done
def c10415 : Cut := ⟨10415,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f10415 : AnnotatedLeaf := [⟨⟨1246231765430321,[12, 0, 9, 6, 2, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨8823630011913579,[6, 2, 7, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15102235378032241,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46885496882551793,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10415 : CornerProof.Search := .done
def c10445 : Cut := ⟨10445,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10445 : AnnotatedLeaf := [⟨⟨9222421020728663,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2494539942490439,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨15280432150763374,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45060200923945458,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10445 : CornerProof.Search := .done
def c10464 : Cut := ⟨10464,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10464 : AnnotatedLeaf := [⟨⟨14298270585078058,[0, 9, 6, 2, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9623065000197497,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24649089039209519,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23487169413442860,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t10464 : CornerProof.Search := .done
def c10467 : Cut := ⟨10467,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f10467 : AnnotatedLeaf := [⟨⟨14298270585078058,[0, 9, 6, 2, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9623065000197497,[0, 9, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24649089039209519,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23487169413442860,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t10467 : CornerProof.Search := .done
def c10508 : Cut := ⟨10508,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10508 : AnnotatedLeaf := [⟨⟨1164788237423389,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14411334268087256,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26077039079400112,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30404432453017178,[6, 2, 1, 3, 4, 12, 0]⟩,.terminal⟩]
def t10508 : CornerProof.Search := .done
def c10514 : Cut := ⟨10514,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f10514 : AnnotatedLeaf := [⟨⟨29896765199960188,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17409337432177223,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨9276286873241894,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨15475204532548629,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10514 : CornerProof.Search := .done
def c10521 : Cut := ⟨10521,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-110753242612235)]⟩
def f10521 : AnnotatedLeaf := [⟨⟨1402738193549721,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨17850780429176604,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨590125322091211,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨52213950093110397,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t10521 : CornerProof.Search := .done
def c10565 : Cut := ⟨10565,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10565 : AnnotatedLeaf := [⟨⟨30884354836341822,[2, 10, 1, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7852498431964566,[4, 7, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10438255722459648,[4, 7, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22882485047161897,[4, 7, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t10565 : CornerProof.Search := .done
def c10567 : Cut := ⟨10567,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10567 : AnnotatedLeaf := [⟨⟨30884354836341822,[2, 10, 1, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7852498431964566,[4, 7, 0, 9, 8, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10438255722459648,[4, 7, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22882485047161897,[4, 7, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t10567 : CornerProof.Search := .done
def c10576 : Cut := ⟨10576,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10576 : AnnotatedLeaf := [⟨⟨16609824720781740,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9661889694299662,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11138000965324067,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34647878657522465,[4, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t10576 : CornerProof.Search := .done
def cuts : List Cut := [c10298,c10327,c10334,c10336,c10337,c10338,c10392,c10410,c10415,c10445,c10464,c10467,c10508,c10514,c10521,c10565,c10567,c10576]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10298,t10298,c10298.box),(f10327,t10327,c10327.box),(f10334,t10334,c10334.box),(f10336,t10336,c10336.box),(f10337,t10337,c10337.box),(f10338,t10338,c10338.box),(f10392,t10392,c10392.box),(f10410,t10410,c10410.box),(f10415,t10415,c10415.box),(f10445,t10445,c10445.box),(f10464,t10464,c10464.box),(f10467,t10467,c10467.box),(f10508,t10508,c10508.box),(f10514,t10514,c10514.box),(f10521,t10521,c10521.box),(f10565,t10565,c10565.box),(f10567,t10567,c10567.box),(f10576,t10576,c10576.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10298 : FifthStrict.CornerKernel.rawCheck f10298 t10298 c10298.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10298 : StrictCut c10298 := physical c10298 f10298 t10298 check10298
theorem check10327 : FifthStrict.CornerKernel.rawCheck f10327 t10327 c10327.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10327 : StrictCut c10327 := physical c10327 f10327 t10327 check10327
theorem check10334 : FifthStrict.CornerKernel.rawCheck f10334 t10334 c10334.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10334 : StrictCut c10334 := physical c10334 f10334 t10334 check10334
theorem check10336 : FifthStrict.CornerKernel.rawCheck f10336 t10336 c10336.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10336 : StrictCut c10336 := physical c10336 f10336 t10336 check10336
theorem check10337 : FifthStrict.CornerKernel.rawCheck f10337 t10337 c10337.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10337 : StrictCut c10337 := physical c10337 f10337 t10337 check10337
theorem check10338 : FifthStrict.CornerKernel.rawCheck f10338 t10338 c10338.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10338 : StrictCut c10338 := physical c10338 f10338 t10338 check10338
theorem check10392 : FifthStrict.CornerKernel.rawCheck f10392 t10392 c10392.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10392 : StrictCut c10392 := physical c10392 f10392 t10392 check10392
theorem check10410 : FifthStrict.CornerKernel.rawCheck f10410 t10410 c10410.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10410 : StrictCut c10410 := physical c10410 f10410 t10410 check10410
theorem check10415 : FifthStrict.CornerKernel.rawCheck f10415 t10415 c10415.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10415 : StrictCut c10415 := physical c10415 f10415 t10415 check10415
theorem check10445 : FifthStrict.CornerKernel.rawCheck f10445 t10445 c10445.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10445 : StrictCut c10445 := physical c10445 f10445 t10445 check10445
theorem check10464 : FifthStrict.CornerKernel.rawCheck f10464 t10464 c10464.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10464 : StrictCut c10464 := physical c10464 f10464 t10464 check10464
theorem check10467 : FifthStrict.CornerKernel.rawCheck f10467 t10467 c10467.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10467 : StrictCut c10467 := physical c10467 f10467 t10467 check10467
theorem check10508 : FifthStrict.CornerKernel.rawCheck f10508 t10508 c10508.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10508 : StrictCut c10508 := physical c10508 f10508 t10508 check10508
theorem check10514 : FifthStrict.CornerKernel.rawCheck f10514 t10514 c10514.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10514 : StrictCut c10514 := physical c10514 f10514 t10514 check10514
theorem check10521 : FifthStrict.CornerKernel.rawCheck f10521 t10521 c10521.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10521 : StrictCut c10521 := physical c10521 f10521 t10521 check10521
theorem check10565 : FifthStrict.CornerKernel.rawCheck f10565 t10565 c10565.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10565 : StrictCut c10565 := physical c10565 f10565 t10565 check10565
theorem check10567 : FifthStrict.CornerKernel.rawCheck f10567 t10567 c10567.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10567 : StrictCut c10567 := physical c10567 f10567 t10567 check10567
theorem check10576 : FifthStrict.CornerKernel.rawCheck f10576 t10576 c10576.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10576 : StrictCut c10576 := physical c10576 f10576 t10576 check10576
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10298
  · exact area10327
  · exact area10334
  · exact area10336
  · exact area10337
  · exact area10338
  · exact area10392
  · exact area10410
  · exact area10415
  · exact area10445
  · exact area10464
  · exact area10467
  · exact area10508
  · exact area10514
  · exact area10521
  · exact area10565
  · exact area10567
  · exact area10576
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0461
