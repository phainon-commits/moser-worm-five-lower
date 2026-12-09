import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0659
def c21389 : Cut := ⟨21389,[(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(1076360310941548,4305441243766194)]⟩
def f21389 : AnnotatedLeaf := [⟨⟨22592484287982268,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16288962846997170,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12286186628677960,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9361496212447130,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11528464061823406,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21389 : CornerProof.Search := .done
def c21398 : Cut := ⟨21398,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(1076360310941548,4305441243766194)]⟩
def f21398 : AnnotatedLeaf := [⟨⟨22592484287982268,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16288962846997170,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12286186628677960,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9361496212447130,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11528464061823406,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t21398 : CornerProof.Search := .done
def c21451 : Cut := ⟨21451,[(10611356628042660,11790396253380733),(130873398412526144,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,4079545190056917),(5381801554707742,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]⟩
def f21451 : AnnotatedLeaf := [⟨⟨6158002570977382,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10146937462230629,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨21658515979812752,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12809524865331960,[0, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21284613159575210,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21451 : CornerProof.Search := .done
def c21472 : Cut := ⟨21472,[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-2708729987846675),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21472 : AnnotatedLeaf := [⟨⟨4247653575363567,[9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18902620261442986,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13769920584345262,[9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17640193551752641,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17497206065023478,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t21472 : CornerProof.Search := .done
def c21473 : Cut := ⟨21473,[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4171977609241025,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21473 : AnnotatedLeaf := [⟨⟨4247653575363567,[9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18902620261442986,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13769920584345262,[9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17640193551752641,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17497206065023478,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t21473 : CornerProof.Search := .done
def c21475 : Cut := ⟨21475,[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4297497614599454,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21475 : AnnotatedLeaf := [⟨⟨4247653575363567,[9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18902620261442986,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13769920584345262,[9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17640193551752641,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17497206065023478,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t21475 : CornerProof.Search := .done
def c21486 : Cut := ⟨21486,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2182633170320121),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]⟩
def f21486 : AnnotatedLeaf := [⟨⟨20633586416327804,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2816379061365351,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨10207925712787639,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12560253364145576,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25839449483301563,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21486 : CornerProof.Search := .done
def c21501 : Cut := ⟨21501,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f21501 : AnnotatedLeaf := [⟨⟨5009286635788965,[2, 10, 1, 8, 4, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨3280224098423441,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32503095756083398,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨21211367840214755,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨10053619707417375,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t21501 : CornerProof.Search := .done
def c21502 : Cut := ⟨21502,[(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3767261088295421,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f21502 : AnnotatedLeaf := [⟨⟨13263199536189149,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14276834286967798,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14891114466887748,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17202240304239613,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12424205443643625,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21502 : CornerProof.Search := .done
def c21508 : Cut := ⟨21508,[(60131020892241743,61310060517579817),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f21508 : AnnotatedLeaf := [⟨⟨11036997558567725,[0, 9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16905325220674046,[2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨11793481456137251,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18628278140479235,[2, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13693511662069677,[2, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t21508 : CornerProof.Search := .done
def c21511 : Cut := ⟨21511,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-6119317785085377),(-4305441243766195,-2152720621883098),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]⟩
def f21511 : AnnotatedLeaf := [⟨⟨126574352074391,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨449597088988970,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨29021814541162697,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10574701244341295,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨31884906811360581,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t21511 : CornerProof.Search := .done
def c21512 : Cut := ⟨21512,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f21512 : AnnotatedLeaf := [⟨⟨126574352074391,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨449597088988970,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨29021814541162697,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10574701244341295,[2, 10, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31884906811360581,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t21512 : CornerProof.Search := .done
def c21514 : Cut := ⟨21514,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f21514 : AnnotatedLeaf := [⟨⟨17542686062648959,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨13753951022485437,[0, 2, 7, 1, 11, 8, 4, 12]⟩,.terminal⟩,⟨⟨16929248524232846,[2, 7, 1, 4, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨21539223458422234,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2292484970138457,[2, 1, 8, 5, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t21514 : CornerProof.Search := .done
def c21516 : Cut := ⟨21516,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f21516 : AnnotatedLeaf := [⟨⟨855244088791142,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13361176462877324,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7369071159896846,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29710020955611020,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20762081370751601,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21516 : CornerProof.Search := .done
def c21529 : Cut := ⟨21529,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f21529 : AnnotatedLeaf := [⟨⟨22308602731745933,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4228329746255228,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16146205296050583,[5, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14491731808059133,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14882724455817057,[5, 12, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t21529 : CornerProof.Search := .done
def c21573 : Cut := ⟨21573,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(538180155470774,1076360310941548)]⟩
def f21573 : AnnotatedLeaf := [⟨⟨5702367121963261,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23438881987484924,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20465760944698384,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7404536898840532,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨15046047084940833,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21573 : CornerProof.Search := .done
def c21579 : Cut := ⟨21579,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-2152720621883098),(-5439393586742557,0),(0,1076360310941548)]⟩
def f21579 : AnnotatedLeaf := [⟨⟨3242687787722297,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15923537978909699,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33544462915291959,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12435987389532178,[0, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6910917966471802,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21579 : CornerProof.Search := .done
def c21590 : Cut := ⟨21590,[(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f21590 : AnnotatedLeaf := [⟨⟨2541389847120251,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27290151472518496,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24064458252194256,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4923384981419885,[9, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13238209484675046,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21590 : CornerProof.Search := .done
def cuts : List Cut := [c21389,c21398,c21451,c21472,c21473,c21475,c21486,c21501,c21502,c21508,c21511,c21512,c21514,c21516,c21529,c21573,c21579,c21590]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21389,t21389,c21389.box),(f21398,t21398,c21398.box),(f21451,t21451,c21451.box),(f21472,t21472,c21472.box),(f21473,t21473,c21473.box),(f21475,t21475,c21475.box),(f21486,t21486,c21486.box),(f21501,t21501,c21501.box),(f21502,t21502,c21502.box),(f21508,t21508,c21508.box),(f21511,t21511,c21511.box),(f21512,t21512,c21512.box),(f21514,t21514,c21514.box),(f21516,t21516,c21516.box),(f21529,t21529,c21529.box),(f21573,t21573,c21573.box),(f21579,t21579,c21579.box),(f21590,t21590,c21590.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21389 : FifthStrict.CornerKernel.rawCheck f21389 t21389 c21389.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21389 : StrictCut c21389 := physical c21389 f21389 t21389 check21389
theorem check21398 : FifthStrict.CornerKernel.rawCheck f21398 t21398 c21398.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21398 : StrictCut c21398 := physical c21398 f21398 t21398 check21398
theorem check21451 : FifthStrict.CornerKernel.rawCheck f21451 t21451 c21451.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21451 : StrictCut c21451 := physical c21451 f21451 t21451 check21451
theorem check21472 : FifthStrict.CornerKernel.rawCheck f21472 t21472 c21472.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21472 : StrictCut c21472 := physical c21472 f21472 t21472 check21472
theorem check21473 : FifthStrict.CornerKernel.rawCheck f21473 t21473 c21473.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21473 : StrictCut c21473 := physical c21473 f21473 t21473 check21473
theorem check21475 : FifthStrict.CornerKernel.rawCheck f21475 t21475 c21475.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21475 : StrictCut c21475 := physical c21475 f21475 t21475 check21475
theorem check21486 : FifthStrict.CornerKernel.rawCheck f21486 t21486 c21486.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21486 : StrictCut c21486 := physical c21486 f21486 t21486 check21486
theorem check21501 : FifthStrict.CornerKernel.rawCheck f21501 t21501 c21501.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21501 : StrictCut c21501 := physical c21501 f21501 t21501 check21501
theorem check21502 : FifthStrict.CornerKernel.rawCheck f21502 t21502 c21502.box = true := check_of_batch batchCheckOK 8 rfl
theorem area21502 : StrictCut c21502 := physical c21502 f21502 t21502 check21502
theorem check21508 : FifthStrict.CornerKernel.rawCheck f21508 t21508 c21508.box = true := check_of_batch batchCheckOK 9 rfl
theorem area21508 : StrictCut c21508 := physical c21508 f21508 t21508 check21508
theorem check21511 : FifthStrict.CornerKernel.rawCheck f21511 t21511 c21511.box = true := check_of_batch batchCheckOK 10 rfl
theorem area21511 : StrictCut c21511 := physical c21511 f21511 t21511 check21511
theorem check21512 : FifthStrict.CornerKernel.rawCheck f21512 t21512 c21512.box = true := check_of_batch batchCheckOK 11 rfl
theorem area21512 : StrictCut c21512 := physical c21512 f21512 t21512 check21512
theorem check21514 : FifthStrict.CornerKernel.rawCheck f21514 t21514 c21514.box = true := check_of_batch batchCheckOK 12 rfl
theorem area21514 : StrictCut c21514 := physical c21514 f21514 t21514 check21514
theorem check21516 : FifthStrict.CornerKernel.rawCheck f21516 t21516 c21516.box = true := check_of_batch batchCheckOK 13 rfl
theorem area21516 : StrictCut c21516 := physical c21516 f21516 t21516 check21516
theorem check21529 : FifthStrict.CornerKernel.rawCheck f21529 t21529 c21529.box = true := check_of_batch batchCheckOK 14 rfl
theorem area21529 : StrictCut c21529 := physical c21529 f21529 t21529 check21529
theorem check21573 : FifthStrict.CornerKernel.rawCheck f21573 t21573 c21573.box = true := check_of_batch batchCheckOK 15 rfl
theorem area21573 : StrictCut c21573 := physical c21573 f21573 t21573 check21573
theorem check21579 : FifthStrict.CornerKernel.rawCheck f21579 t21579 c21579.box = true := check_of_batch batchCheckOK 16 rfl
theorem area21579 : StrictCut c21579 := physical c21579 f21579 t21579 check21579
theorem check21590 : FifthStrict.CornerKernel.rawCheck f21590 t21590 c21590.box = true := check_of_batch batchCheckOK 17 rfl
theorem area21590 : StrictCut c21590 := physical c21590 f21590 t21590 check21590
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21389
  · exact area21398
  · exact area21451
  · exact area21472
  · exact area21473
  · exact area21475
  · exact area21486
  · exact area21501
  · exact area21502
  · exact area21508
  · exact area21511
  · exact area21512
  · exact area21514
  · exact area21516
  · exact area21529
  · exact area21573
  · exact area21579
  · exact area21590
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0659
