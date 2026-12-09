import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0530
def c27275 : Cut := ⟨27275,[(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-10878787173485114),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27275 : AnnotatedLeaf := [⟨⟨429546703159946,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21789670168449006,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27728760543760065,[8, 0, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22109616622558918,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27275 : CornerProof.Search := .done
def c27284 : Cut := ⟨27284,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]⟩
def f27284 : AnnotatedLeaf := [⟨⟨21506810100665753,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14690836524045935,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21977501978251732,[0, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13882445434964514,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27284 : CornerProof.Search := .done
def c27299 : Cut := ⟨27299,[(66026219018932111,75458536021636699),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-4079545190056918,0),(-7534522176590841,-6996342021120067),(0,679924198342819),(-2152720621883098,0)]⟩
def f27299 : AnnotatedLeaf := [⟨⟨14640212389296995,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13523867823826958,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25026912056144011,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18866601768659970,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27299 : CornerProof.Search := .done
def c27307 : Cut := ⟨27307,[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def f27307 : AnnotatedLeaf := [⟨⟨28664685215607710,[4, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4103863871439980,[4, 2, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21600213964303882,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17688830986576361,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27307 : CornerProof.Search := .done
def c27313 : Cut := ⟨27313,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f27313 : AnnotatedLeaf := [⟨⟨28664685215607710,[4, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4103863871439980,[4, 2, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21600213964303882,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17688830986576361,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t27313 : CornerProof.Search := .done
def c27314 : Cut := ⟨27314,[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f27314 : AnnotatedLeaf := [⟨⟨28664685215607710,[4, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4103863871439980,[4, 2, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21600213964303882,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17688830986576361,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t27314 : CornerProof.Search := .done
def c27326 : Cut := ⟨27326,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27326 : AnnotatedLeaf := [⟨⟨6160349702987980,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14273693310720519,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33749150980408326,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17874400043811108,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27326 : CornerProof.Search := .done
def c27335 : Cut := ⟨27335,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27335 : AnnotatedLeaf := [⟨⟨15213235201731275,[0, 9, 6, 2, 10, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨22871544326486337,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10558527196783,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨33962255982513540,[0, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t27335 : CornerProof.Search := .done
def c27347 : Cut := ⟨27347,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27347 : AnnotatedLeaf := [⟨⟨12180022373942030,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9419398092136307,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16853055850032706,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33605117721816892,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27347 : CornerProof.Search := .done
def c27349 : Cut := ⟨27349,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27349 : AnnotatedLeaf := [⟨⟨12180022373942030,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9419398092136307,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16853055850032706,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33605117721816892,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t27349 : CornerProof.Search := .done
def c27355 : Cut := ⟨27355,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(-339962099171410,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-6458161865649292,-4305441243766195)]⟩
def f27355 : AnnotatedLeaf := [⟨⟨37044520071889065,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1671138463937383,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10742861547144449,[0, 9, 6, 2, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22599073954957036,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27355 : CornerProof.Search := .done
def c27371 : Cut := ⟨27371,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,14148475504056880),(2719696793371278,3399620991714097),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f27371 : AnnotatedLeaf := [⟨⟨15774149543895165,[0, 2, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨538183830946254,[2, 7, 1, 3, 5, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨29800527587018621,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25944733076067895,[2, 7, 1, 3, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t27371 : CornerProof.Search := .done
def c27374 : Cut := ⟨27374,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f27374 : AnnotatedLeaf := [⟨⟨10703445899090515,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19235843903715138,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17227930871329008,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24890373363793273,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t27374 : CornerProof.Search := .done
def c27388 : Cut := ⟨27388,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27388 : AnnotatedLeaf := [⟨⟨24942323214157323,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16951745642596676,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18590392328576041,[0, 6, 2, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11573132852597894,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t27388 : CornerProof.Search := .done
def c27393 : Cut := ⟨27393,[(66026219018932111,75458536021636699),(339563412097365133,360786125353450453),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f27393 : AnnotatedLeaf := [⟨⟨36061382904139799,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9941927338182043,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17847585035168992,[12, 0, 9, 6, 2, 1, 3, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8206698760437099,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27393 : CornerProof.Search := .done
def c27402 : Cut := ⟨27402,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f27402 : AnnotatedLeaf := [⟨⟨12179603274795502,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18329469888737789,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15897434074842171,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨25651086799552472,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27402 : CornerProof.Search := .done
def c27413 : Cut := ⟨27413,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27413 : AnnotatedLeaf := [⟨⟨5626185383664348,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31336136319957916,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29664012542151781,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5431259792153889,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27413 : CornerProof.Search := .done
def c27424 : Cut := ⟨27424,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(0,10611356628042660),(16318180760227669,21757574346970226),(-11839963420357035,-10763603109415486),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27424 : AnnotatedLeaf := [⟨⟨4444007060352407,[0, 9, 6, 2, 7, 3, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7721497726003613,[0, 2, 7, 3, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33418891283151736,[0, 9, 6, 2, 7, 3, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26473197968420178,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27424 : CornerProof.Search := .done
def cuts : List Cut := [c27275,c27284,c27299,c27307,c27313,c27314,c27326,c27335,c27347,c27349,c27355,c27371,c27374,c27388,c27393,c27402,c27413,c27424]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27275,t27275,c27275.box),(f27284,t27284,c27284.box),(f27299,t27299,c27299.box),(f27307,t27307,c27307.box),(f27313,t27313,c27313.box),(f27314,t27314,c27314.box),(f27326,t27326,c27326.box),(f27335,t27335,c27335.box),(f27347,t27347,c27347.box),(f27349,t27349,c27349.box),(f27355,t27355,c27355.box),(f27371,t27371,c27371.box),(f27374,t27374,c27374.box),(f27388,t27388,c27388.box),(f27393,t27393,c27393.box),(f27402,t27402,c27402.box),(f27413,t27413,c27413.box),(f27424,t27424,c27424.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27275 : FifthStrict.CornerKernel.rawCheck f27275 t27275 c27275.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27275 : StrictCut c27275 := physical c27275 f27275 t27275 check27275
theorem check27284 : FifthStrict.CornerKernel.rawCheck f27284 t27284 c27284.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27284 : StrictCut c27284 := physical c27284 f27284 t27284 check27284
theorem check27299 : FifthStrict.CornerKernel.rawCheck f27299 t27299 c27299.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27299 : StrictCut c27299 := physical c27299 f27299 t27299 check27299
theorem check27307 : FifthStrict.CornerKernel.rawCheck f27307 t27307 c27307.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27307 : StrictCut c27307 := physical c27307 f27307 t27307 check27307
theorem check27313 : FifthStrict.CornerKernel.rawCheck f27313 t27313 c27313.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27313 : StrictCut c27313 := physical c27313 f27313 t27313 check27313
theorem check27314 : FifthStrict.CornerKernel.rawCheck f27314 t27314 c27314.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27314 : StrictCut c27314 := physical c27314 f27314 t27314 check27314
theorem check27326 : FifthStrict.CornerKernel.rawCheck f27326 t27326 c27326.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27326 : StrictCut c27326 := physical c27326 f27326 t27326 check27326
theorem check27335 : FifthStrict.CornerKernel.rawCheck f27335 t27335 c27335.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27335 : StrictCut c27335 := physical c27335 f27335 t27335 check27335
theorem check27347 : FifthStrict.CornerKernel.rawCheck f27347 t27347 c27347.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27347 : StrictCut c27347 := physical c27347 f27347 t27347 check27347
theorem check27349 : FifthStrict.CornerKernel.rawCheck f27349 t27349 c27349.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27349 : StrictCut c27349 := physical c27349 f27349 t27349 check27349
theorem check27355 : FifthStrict.CornerKernel.rawCheck f27355 t27355 c27355.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27355 : StrictCut c27355 := physical c27355 f27355 t27355 check27355
theorem check27371 : FifthStrict.CornerKernel.rawCheck f27371 t27371 c27371.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27371 : StrictCut c27371 := physical c27371 f27371 t27371 check27371
theorem check27374 : FifthStrict.CornerKernel.rawCheck f27374 t27374 c27374.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27374 : StrictCut c27374 := physical c27374 f27374 t27374 check27374
theorem check27388 : FifthStrict.CornerKernel.rawCheck f27388 t27388 c27388.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27388 : StrictCut c27388 := physical c27388 f27388 t27388 check27388
theorem check27393 : FifthStrict.CornerKernel.rawCheck f27393 t27393 c27393.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27393 : StrictCut c27393 := physical c27393 f27393 t27393 check27393
theorem check27402 : FifthStrict.CornerKernel.rawCheck f27402 t27402 c27402.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27402 : StrictCut c27402 := physical c27402 f27402 t27402 check27402
theorem check27413 : FifthStrict.CornerKernel.rawCheck f27413 t27413 c27413.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27413 : StrictCut c27413 := physical c27413 f27413 t27413 check27413
theorem check27424 : FifthStrict.CornerKernel.rawCheck f27424 t27424 c27424.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27424 : StrictCut c27424 := physical c27424 f27424 t27424 check27424
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27275
  · exact area27284
  · exact area27299
  · exact area27307
  · exact area27313
  · exact area27314
  · exact area27326
  · exact area27335
  · exact area27347
  · exact area27349
  · exact area27355
  · exact area27371
  · exact area27374
  · exact area27388
  · exact area27393
  · exact area27402
  · exact area27413
  · exact area27424
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0530
