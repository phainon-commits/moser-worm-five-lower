import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0640
def c16519 : Cut := ⟨16519,[(58951981266903670,61310060517579817),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f16519 : AnnotatedLeaf := [⟨⟨106362341061940,[0, 7, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨24853811052348052,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨14231765158477670,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨29538789659917584,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3326865826122687,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t16519 : CornerProof.Search := .done
def c16536 : Cut := ⟨16536,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f16536 : AnnotatedLeaf := [⟨⟨72218786875790,[0, 9, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨296929673307128,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨52196089033161028,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19448011796809888,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44344747774099,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t16536 : CornerProof.Search := .done
def c16543 : Cut := ⟨16543,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1086067910010338),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16543 : AnnotatedLeaf := [⟨⟨23592173157139640,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4962994819766367,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4191568195562492,[5, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20708955561214933,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18601902304244502,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16543 : CornerProof.Search := .done
def c16544 : Cut := ⟨16544,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16544 : AnnotatedLeaf := [⟨⟨13700933999206702,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12428632229871325,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10022721184898408,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5062910378999606,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30842396244951893,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16544 : CornerProof.Search := .done
def c16546 : Cut := ⟨16546,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16546 : AnnotatedLeaf := [⟨⟨13700933999206702,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12428632229871325,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10022721184898408,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5062910378999606,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30842396244951893,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16546 : CornerProof.Search := .done
def c16547 : Cut := ⟨16547,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f16547 : AnnotatedLeaf := [⟨⟨13700933999206702,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12428632229871325,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10022721184898408,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5062910378999606,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30842396244951893,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16547 : CornerProof.Search := .done
def c16561 : Cut := ⟨16561,[(59541501079572706,60131020892241743),(328952055469322472,330720614907329582),(3537118876014220,3979258735515997),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16561 : AnnotatedLeaf := [⟨⟨23592173157139640,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4962994819766367,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4191568195562492,[5, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20708955561214933,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18601902304244502,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16561 : CornerProof.Search := .done
def c16585 : Cut := ⟨16585,[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(0,7074237752028440),(0,5439393586742556),(2690900777353871,3229080932824645),(-10878787173485114,-8159090380113836),(224546595116931,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16585 : AnnotatedLeaf := [⟨⟨7680024041006361,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28712933827654002,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9498176209739776,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20015278648632418,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6151181310895376,[9, 2, 10, 1, 5, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t16585 : CornerProof.Search := .done
def c16682 : Cut := ⟨16682,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f16682 : AnnotatedLeaf := [⟨⟨2965994909997280,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12231086348244977,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26547742846489107,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1255789484703512,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29056980448493057,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16682 : CornerProof.Search := .done
def c16684 : Cut := ⟨16684,[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]⟩
def f16684 : AnnotatedLeaf := [⟨⟨11735405977910555,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25896502524532973,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3208514398449528,[0, 9, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14294955705281261,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16922215431753617,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t16684 : CornerProof.Search := .done
def c16710 : Cut := ⟨16710,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f16710 : AnnotatedLeaf := [⟨⟨38832986025088329,[6, 2, 7, 10, 1, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5561490568153807,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10992447940016779,[4, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6210463886143913,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10460205618525106,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16710 : CornerProof.Search := .done
def c16717 : Cut := ⟨16717,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f16717 : AnnotatedLeaf := [⟨⟨6179672307117220,[4, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4954803816879293,[2, 7, 1, 5, 4, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21250899717167873,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4459233838778937,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35212984357984610,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t16717 : CornerProof.Search := .done
def c16727 : Cut := ⟨16727,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16727 : AnnotatedLeaf := [⟨⟨10693049995190425,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11202392701017878,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1882441519906048,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16901202771912608,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31378507049900975,[0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16727 : CornerProof.Search := .done
def c16729 : Cut := ⟨16729,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f16729 : AnnotatedLeaf := [⟨⟨10693049995190425,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11202392701017878,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1882441519906048,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16901202771912608,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31378507049900975,[0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16729 : CornerProof.Search := .done
def c16730 : Cut := ⟨16730,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16730 : AnnotatedLeaf := [⟨⟨10693049995190425,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11202392701017878,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1882441519906048,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16901202771912608,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31378507049900975,[0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16730 : CornerProof.Search := .done
def c16732 : Cut := ⟨16732,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16732 : AnnotatedLeaf := [⟨⟨10693049995190425,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11202392701017878,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1882441519906048,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16901202771912608,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31378507049900975,[0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16732 : CornerProof.Search := .done
def c16733 : Cut := ⟨16733,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(-11032693187150874,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f16733 : AnnotatedLeaf := [⟨⟨10693049995190425,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11202392701017878,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1882441519906048,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16901202771912608,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31378507049900975,[0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16733 : CornerProof.Search := .done
def c16746 : Cut := ⟨16746,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16746 : AnnotatedLeaf := [⟨⟨2310745952027222,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩,⟨⟨785451770192229,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37772581066906628,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨27156151197800374,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4032664051001480,[6, 2, 7, 1, 12, 0]⟩,.terminal⟩]
def t16746 : CornerProof.Search := .done
def cuts : List Cut := [c16519,c16536,c16543,c16544,c16546,c16547,c16561,c16585,c16682,c16684,c16710,c16717,c16727,c16729,c16730,c16732,c16733,c16746]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16519,t16519,c16519.box),(f16536,t16536,c16536.box),(f16543,t16543,c16543.box),(f16544,t16544,c16544.box),(f16546,t16546,c16546.box),(f16547,t16547,c16547.box),(f16561,t16561,c16561.box),(f16585,t16585,c16585.box),(f16682,t16682,c16682.box),(f16684,t16684,c16684.box),(f16710,t16710,c16710.box),(f16717,t16717,c16717.box),(f16727,t16727,c16727.box),(f16729,t16729,c16729.box),(f16730,t16730,c16730.box),(f16732,t16732,c16732.box),(f16733,t16733,c16733.box),(f16746,t16746,c16746.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16519 : FifthStrict.CornerKernel.rawCheck f16519 t16519 c16519.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16519 : StrictCut c16519 := physical c16519 f16519 t16519 check16519
theorem check16536 : FifthStrict.CornerKernel.rawCheck f16536 t16536 c16536.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16536 : StrictCut c16536 := physical c16536 f16536 t16536 check16536
theorem check16543 : FifthStrict.CornerKernel.rawCheck f16543 t16543 c16543.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16543 : StrictCut c16543 := physical c16543 f16543 t16543 check16543
theorem check16544 : FifthStrict.CornerKernel.rawCheck f16544 t16544 c16544.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16544 : StrictCut c16544 := physical c16544 f16544 t16544 check16544
theorem check16546 : FifthStrict.CornerKernel.rawCheck f16546 t16546 c16546.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16546 : StrictCut c16546 := physical c16546 f16546 t16546 check16546
theorem check16547 : FifthStrict.CornerKernel.rawCheck f16547 t16547 c16547.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16547 : StrictCut c16547 := physical c16547 f16547 t16547 check16547
theorem check16561 : FifthStrict.CornerKernel.rawCheck f16561 t16561 c16561.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16561 : StrictCut c16561 := physical c16561 f16561 t16561 check16561
theorem check16585 : FifthStrict.CornerKernel.rawCheck f16585 t16585 c16585.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16585 : StrictCut c16585 := physical c16585 f16585 t16585 check16585
theorem check16682 : FifthStrict.CornerKernel.rawCheck f16682 t16682 c16682.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16682 : StrictCut c16682 := physical c16682 f16682 t16682 check16682
theorem check16684 : FifthStrict.CornerKernel.rawCheck f16684 t16684 c16684.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16684 : StrictCut c16684 := physical c16684 f16684 t16684 check16684
theorem check16710 : FifthStrict.CornerKernel.rawCheck f16710 t16710 c16710.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16710 : StrictCut c16710 := physical c16710 f16710 t16710 check16710
theorem check16717 : FifthStrict.CornerKernel.rawCheck f16717 t16717 c16717.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16717 : StrictCut c16717 := physical c16717 f16717 t16717 check16717
theorem check16727 : FifthStrict.CornerKernel.rawCheck f16727 t16727 c16727.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16727 : StrictCut c16727 := physical c16727 f16727 t16727 check16727
theorem check16729 : FifthStrict.CornerKernel.rawCheck f16729 t16729 c16729.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16729 : StrictCut c16729 := physical c16729 f16729 t16729 check16729
theorem check16730 : FifthStrict.CornerKernel.rawCheck f16730 t16730 c16730.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16730 : StrictCut c16730 := physical c16730 f16730 t16730 check16730
theorem check16732 : FifthStrict.CornerKernel.rawCheck f16732 t16732 c16732.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16732 : StrictCut c16732 := physical c16732 f16732 t16732 check16732
theorem check16733 : FifthStrict.CornerKernel.rawCheck f16733 t16733 c16733.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16733 : StrictCut c16733 := physical c16733 f16733 t16733 check16733
theorem check16746 : FifthStrict.CornerKernel.rawCheck f16746 t16746 c16746.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16746 : StrictCut c16746 := physical c16746 f16746 t16746 check16746
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16519
  · exact area16536
  · exact area16543
  · exact area16544
  · exact area16546
  · exact area16547
  · exact area16561
  · exact area16585
  · exact area16682
  · exact area16684
  · exact area16710
  · exact area16717
  · exact area16727
  · exact area16729
  · exact area16730
  · exact area16732
  · exact area16733
  · exact area16746
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0640
