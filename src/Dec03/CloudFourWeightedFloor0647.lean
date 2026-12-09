import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0647
def c18279 : Cut := ⟨18279,[(58951981266903670,60131020892241743),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-6799241983428197,-6459279884256787),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f18279 : AnnotatedLeaf := [⟨⟨20233527101566532,[0, 9, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18645144263954300,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14388746647925816,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9606935609118047,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9183240415363239,[4, 12, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18279 : CornerProof.Search := .done
def c18296 : Cut := ⟨18296,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2168025654856752),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f18296 : AnnotatedLeaf := [⟨⟨3907519037269944,[2, 10, 1, 8, 5, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨19860631326299828,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9022559276681458,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26234609392072497,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13032275005604207,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t18296 : CornerProof.Search := .done
def c18297 : Cut := ⟨18297,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-339962099171410,0),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]⟩
def f18297 : AnnotatedLeaf := [⟨⟨16219318013218690,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25377181689542188,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6409280005057314,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15222317325661498,[2, 10, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨8829497004448244,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t18297 : CornerProof.Search := .done
def c18298 : Cut := ⟨18298,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-339962099171410,0),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-470907636036929,-403635116603082)]⟩
def f18298 : AnnotatedLeaf := [⟨⟨16219318013218690,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25377181689542188,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6409280005057314,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15222317325661498,[2, 10, 1, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨8829497004448244,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t18298 : CornerProof.Search := .done
def c18323 : Cut := ⟨18323,[(61310060517579817,62489100142917890),(328952055469322472,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f18323 : AnnotatedLeaf := [⟨⟨12820801302338143,[0, 9, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨11341791442535968,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16012585224488757,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13750854721423578,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18131561347141487,[4, 0, 9, 2, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩]
def t18323 : CornerProof.Search := .done
def c18326 : Cut := ⟨18326,[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-1883630544147711,-1614540466412324),(-9178976677628066,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f18326 : AnnotatedLeaf := [⟨⟨15849187136017976,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5877522133179638,[2, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11716029330585786,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2565230820142250,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36049624618002284,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t18326 : CornerProof.Search := .done
def c18354 : Cut := ⟨18354,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18354 : AnnotatedLeaf := [⟨⟨8519765083410676,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5735961386812426,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12812086296627226,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25792334625439864,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19197446645637742,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t18354 : CornerProof.Search := .done
def c18405 : Cut := ⟨18405,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18405 : AnnotatedLeaf := [⟨⟨1260288184414488,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23259487640979763,[9, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33033165469057233,[4, 0, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨6669779959301531,[5, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7834872784174919,[9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t18405 : CornerProof.Search := .done
def c18440 : Cut := ⟨18440,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18440 : AnnotatedLeaf := [⟨⟨12985769945142806,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16670916717603247,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13874865898945580,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26120520190789146,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2405521285447154,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18440 : CornerProof.Search := .done
def c18441 : Cut := ⟨18441,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-2922167463690779),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18441 : AnnotatedLeaf := [⟨⟨12985769945142806,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16670916717603247,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13874865898945580,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26120520190789146,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2405521285447154,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18441 : CornerProof.Search := .done
def c18446 : Cut := ⟨18446,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18446 : AnnotatedLeaf := [⟨⟨12985769945142806,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16670916717603247,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13874865898945580,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26120520190789146,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2405521285447154,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18446 : CornerProof.Search := .done
def c18450 : Cut := ⟨18450,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f18450 : AnnotatedLeaf := [⟨⟨11736804892304403,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5439081139575727,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34194513714804332,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8155960262130461,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12531234029113012,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18450 : CornerProof.Search := .done
def c18470 : Cut := ⟨18470,[(60720540704910780,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1529829446271345,-1359848396685640),(-1076360310941549,0)]⟩
def f18470 : AnnotatedLeaf := [⟨⟨12985769945142806,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16670916717603247,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13874865898945580,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26120520190789146,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2405521285447154,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t18470 : CornerProof.Search := .done
def c18479 : Cut := ⟨18479,[(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,14148475504056880),(10878787173485113,16318180760227669),(2152720621883097,6458161865649291),(0,8159090380113834),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f18479 : AnnotatedLeaf := [⟨⟨3145233707595796,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8621857867910681,[0, 9, 2, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5535116912275173,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5408776819438999,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49346608730707286,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18479 : CornerProof.Search := .done
def c18480 : Cut := ⟨18480,[(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f18480 : AnnotatedLeaf := [⟨⟨3145233707595796,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8621857867910681,[0, 9, 2, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5535116912275173,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5408776819438999,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49346608730707286,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18480 : CornerProof.Search := .done
def c18483 : Cut := ⟨18483,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18483 : AnnotatedLeaf := [⟨⟨20279321956596577,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9872490839127245,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22287770448964004,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9721581340509553,[2, 10, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9896429452730555,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18483 : CornerProof.Search := .done
def c18485 : Cut := ⟨18485,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18485 : AnnotatedLeaf := [⟨⟨8506321658378990,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7891006154333623,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4220049247836359,[2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21305723080266967,[0, 9, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨30134493897111995,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t18485 : CornerProof.Search := .done
def c18489 : Cut := ⟨18489,[(58362461454234633,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18489 : AnnotatedLeaf := [⟨⟨20279321956596577,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9872490839127245,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22287770448964004,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9721581340509553,[2, 10, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9896429452730555,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18489 : CornerProof.Search := .done
def cuts : List Cut := [c18279,c18296,c18297,c18298,c18323,c18326,c18354,c18405,c18440,c18441,c18446,c18450,c18470,c18479,c18480,c18483,c18485,c18489]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18279,t18279,c18279.box),(f18296,t18296,c18296.box),(f18297,t18297,c18297.box),(f18298,t18298,c18298.box),(f18323,t18323,c18323.box),(f18326,t18326,c18326.box),(f18354,t18354,c18354.box),(f18405,t18405,c18405.box),(f18440,t18440,c18440.box),(f18441,t18441,c18441.box),(f18446,t18446,c18446.box),(f18450,t18450,c18450.box),(f18470,t18470,c18470.box),(f18479,t18479,c18479.box),(f18480,t18480,c18480.box),(f18483,t18483,c18483.box),(f18485,t18485,c18485.box),(f18489,t18489,c18489.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18279 : FifthStrict.CornerKernel.rawCheck f18279 t18279 c18279.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18279 : StrictCut c18279 := physical c18279 f18279 t18279 check18279
theorem check18296 : FifthStrict.CornerKernel.rawCheck f18296 t18296 c18296.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18296 : StrictCut c18296 := physical c18296 f18296 t18296 check18296
theorem check18297 : FifthStrict.CornerKernel.rawCheck f18297 t18297 c18297.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18297 : StrictCut c18297 := physical c18297 f18297 t18297 check18297
theorem check18298 : FifthStrict.CornerKernel.rawCheck f18298 t18298 c18298.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18298 : StrictCut c18298 := physical c18298 f18298 t18298 check18298
theorem check18323 : FifthStrict.CornerKernel.rawCheck f18323 t18323 c18323.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18323 : StrictCut c18323 := physical c18323 f18323 t18323 check18323
theorem check18326 : FifthStrict.CornerKernel.rawCheck f18326 t18326 c18326.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18326 : StrictCut c18326 := physical c18326 f18326 t18326 check18326
theorem check18354 : FifthStrict.CornerKernel.rawCheck f18354 t18354 c18354.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18354 : StrictCut c18354 := physical c18354 f18354 t18354 check18354
theorem check18405 : FifthStrict.CornerKernel.rawCheck f18405 t18405 c18405.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18405 : StrictCut c18405 := physical c18405 f18405 t18405 check18405
theorem check18440 : FifthStrict.CornerKernel.rawCheck f18440 t18440 c18440.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18440 : StrictCut c18440 := physical c18440 f18440 t18440 check18440
theorem check18441 : FifthStrict.CornerKernel.rawCheck f18441 t18441 c18441.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18441 : StrictCut c18441 := physical c18441 f18441 t18441 check18441
theorem check18446 : FifthStrict.CornerKernel.rawCheck f18446 t18446 c18446.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18446 : StrictCut c18446 := physical c18446 f18446 t18446 check18446
theorem check18450 : FifthStrict.CornerKernel.rawCheck f18450 t18450 c18450.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18450 : StrictCut c18450 := physical c18450 f18450 t18450 check18450
theorem check18470 : FifthStrict.CornerKernel.rawCheck f18470 t18470 c18470.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18470 : StrictCut c18470 := physical c18470 f18470 t18470 check18470
theorem check18479 : FifthStrict.CornerKernel.rawCheck f18479 t18479 c18479.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18479 : StrictCut c18479 := physical c18479 f18479 t18479 check18479
theorem check18480 : FifthStrict.CornerKernel.rawCheck f18480 t18480 c18480.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18480 : StrictCut c18480 := physical c18480 f18480 t18480 check18480
theorem check18483 : FifthStrict.CornerKernel.rawCheck f18483 t18483 c18483.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18483 : StrictCut c18483 := physical c18483 f18483 t18483 check18483
theorem check18485 : FifthStrict.CornerKernel.rawCheck f18485 t18485 c18485.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18485 : StrictCut c18485 := physical c18485 f18485 t18485 check18485
theorem check18489 : FifthStrict.CornerKernel.rawCheck f18489 t18489 c18489.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18489 : StrictCut c18489 := physical c18489 f18489 t18489 check18489
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18279
  · exact area18296
  · exact area18297
  · exact area18298
  · exact area18323
  · exact area18326
  · exact area18354
  · exact area18405
  · exact area18440
  · exact area18441
  · exact area18446
  · exact area18450
  · exact area18470
  · exact area18479
  · exact area18480
  · exact area18483
  · exact area18485
  · exact area18489
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0647
