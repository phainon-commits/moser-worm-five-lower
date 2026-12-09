import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0743
def c30750 : Cut := ⟨30750,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30750 : AnnotatedLeaf := [⟨⟨13842721078335000,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18480889915257820,[7, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1985320380596534,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨7474302052511972,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18070496409233925,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12203864201992683,[0, 9, 2, 5, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30750 : CornerProof.Search := .done
def c30852 : Cut := ⟨30852,[(58951981266903670,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f30852 : AnnotatedLeaf := [⟨⟨192622126789395,[8, 1, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨5904556274869779,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5834755524607319,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50237065759472411,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2867898658703299,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7020695693485729,[0, 2, 1, 6, 12]⟩,.terminal⟩]
def t30852 : CornerProof.Search := .done
def c30959 : Cut := ⟨30959,[(56593902016227524,58951981266903670),(328952055469322472,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30959 : AnnotatedLeaf := [⟨⟨14271745536167826,[4, 9, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨619334589029760,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12960894392590884,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨21211816780237428,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10398615985686872,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12595186754215162,[2, 10, 1, 5, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t30959 : CornerProof.Search := .done
def c30975 : Cut := ⟨30975,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30975 : AnnotatedLeaf := [⟨⟨12646348642193221,[0, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1702224686466097,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17418259116477178,[2, 7, 1, 3, 4, 12, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨14181502680793206,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12661343178994168,[0, 6, 2, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13447915733004063,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t30975 : CornerProof.Search := .done
def c30996 : Cut := ⟨30996,[(58951981266903670,60131020892241743),(330720614907329582,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f30996 : AnnotatedLeaf := [⟨⟨4849033784391311,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23577594801424262,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨447249668300746,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6473209430366240,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26965169579481893,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9745336773963482,[2, 7, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t30996 : CornerProof.Search := .done
def c31014 : Cut := ⟨31014,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f31014 : AnnotatedLeaf := [⟨⟨2865496399765364,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37805364245774936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨11168196700105661,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2268803748553536,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13493621432556756,[2, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4456111511171680,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t31014 : CornerProof.Search := .done
def c31022 : Cut := ⟨31022,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(1768559438007110,3537118876014220),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f31022 : AnnotatedLeaf := [⟨⟨3319836463709099,[12, 0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨7772819234147652,[12, 0, 9, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨3315023448772929,[0, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨16664381975186052,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨22145009078964933,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨18840523837147267,[12, 0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩]
def t31022 : CornerProof.Search := .done
def c31046 : Cut := ⟨31046,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31046 : AnnotatedLeaf := [⟨⟨9283654483278183,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4953944674185579,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6985126761011220,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25774409434231801,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9611240483507996,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15449218201713154,[0, 2, 1, 4, 12]⟩,.terminal⟩]
def t31046 : CornerProof.Search := .done
def c31047 : Cut := ⟨31047,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,0)]⟩
def f31047 : AnnotatedLeaf := [⟨⟨972718000912069,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨11345661162854248,[2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨8545545930008705,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨21594645302973683,[2, 10, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13701759086061130,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15897264555118098,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t31047 : CornerProof.Search := .done
def c31065 : Cut := ⟨31065,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f31065 : AnnotatedLeaf := [⟨⟨743882825055659,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8774428582301323,[0, 9, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13579678736252343,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10546117077650360,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20549559047113860,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17863927769554388,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31065 : CornerProof.Search := .done
def c31067 : Cut := ⟨31067,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f31067 : AnnotatedLeaf := [⟨⟨14795998947255957,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6907430941562769,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7478246917551228,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5425407562602357,[0, 6, 2, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26397650094302185,[0, 6, 2, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11052859574653437,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31067 : CornerProof.Search := .done
def c31075 : Cut := ⟨31075,[(61310060517579817,62489100142917890),(334257733783343802,339563412097365133),(5305678314021330,6189958033024885),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f31075 : AnnotatedLeaf := [⟨⟨10836963648868807,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨6575309715329234,[2, 10, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8225077698314819,[4, 0, 6, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨13987072845334803,[2, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13691321673978165,[2, 7, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18741848456102105,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31075 : CornerProof.Search := .done
def c31137 : Cut := ⟨31137,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1076360310941548,2152720621883097),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f31137 : AnnotatedLeaf := [⟨⟨14997774003356390,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17221528211032296,[4, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8061484774171244,[4, 0, 2, 10, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨6467639103057580,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16956183254424091,[4, 0, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8352984691886333,[4, 9, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩]
def t31137 : CornerProof.Search := .done
def c31143 : Cut := ⟨31143,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f31143 : AnnotatedLeaf := [⟨⟨13325309966246620,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4990815180951315,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9284350208632970,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22940196213339852,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7384684109723581,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14132238359033594,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31143 : CornerProof.Search := .done
def c31193 : Cut := ⟨31193,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f31193 : AnnotatedLeaf := [⟨⟨4537270627854944,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6536144683587363,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8992892507675137,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨10067738744450761,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19226946232003335,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22696601242356392,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t31193 : CornerProof.Search := .done
def c31204 : Cut := ⟨31204,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-1359848396685640),(-6187053094416932,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31204 : AnnotatedLeaf := [⟨⟨26720462377382229,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨299170015963361,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨24156449258521626,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4483874005117801,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7625096987029446,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8772541393913470,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31204 : CornerProof.Search := .done
def c31237 : Cut := ⟨31237,[(58951981266903670,61310060517579817),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-4079545190056918,-1359848396685640),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31237 : AnnotatedLeaf := [⟨⟨11159058788375335,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10036175716822297,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9530919828988957,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10128075162012103,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19511868444012766,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11691496097716475,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31237 : CornerProof.Search := .done
def c31249 : Cut := ⟨31249,[(61310060517579817,66026219018932111),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31249 : AnnotatedLeaf := [⟨⟨7085453197708573,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5994359630802060,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15001857131924775,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4856966249480010,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12763660206726819,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26355297621285697,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31249 : CornerProof.Search := .done
def cuts : List Cut := [c30750,c30852,c30959,c30975,c30996,c31014,c31022,c31046,c31047,c31065,c31067,c31075,c31137,c31143,c31193,c31204,c31237,c31249]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30750,t30750,c30750.box),(f30852,t30852,c30852.box),(f30959,t30959,c30959.box),(f30975,t30975,c30975.box),(f30996,t30996,c30996.box),(f31014,t31014,c31014.box),(f31022,t31022,c31022.box),(f31046,t31046,c31046.box),(f31047,t31047,c31047.box),(f31065,t31065,c31065.box),(f31067,t31067,c31067.box),(f31075,t31075,c31075.box),(f31137,t31137,c31137.box),(f31143,t31143,c31143.box),(f31193,t31193,c31193.box),(f31204,t31204,c31204.box),(f31237,t31237,c31237.box),(f31249,t31249,c31249.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30750 : FifthStrict.CornerKernel.rawCheck f30750 t30750 c30750.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30750 : StrictCut c30750 := physical c30750 f30750 t30750 check30750
theorem check30852 : FifthStrict.CornerKernel.rawCheck f30852 t30852 c30852.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30852 : StrictCut c30852 := physical c30852 f30852 t30852 check30852
theorem check30959 : FifthStrict.CornerKernel.rawCheck f30959 t30959 c30959.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30959 : StrictCut c30959 := physical c30959 f30959 t30959 check30959
theorem check30975 : FifthStrict.CornerKernel.rawCheck f30975 t30975 c30975.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30975 : StrictCut c30975 := physical c30975 f30975 t30975 check30975
theorem check30996 : FifthStrict.CornerKernel.rawCheck f30996 t30996 c30996.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30996 : StrictCut c30996 := physical c30996 f30996 t30996 check30996
theorem check31014 : FifthStrict.CornerKernel.rawCheck f31014 t31014 c31014.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31014 : StrictCut c31014 := physical c31014 f31014 t31014 check31014
theorem check31022 : FifthStrict.CornerKernel.rawCheck f31022 t31022 c31022.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31022 : StrictCut c31022 := physical c31022 f31022 t31022 check31022
theorem check31046 : FifthStrict.CornerKernel.rawCheck f31046 t31046 c31046.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31046 : StrictCut c31046 := physical c31046 f31046 t31046 check31046
theorem check31047 : FifthStrict.CornerKernel.rawCheck f31047 t31047 c31047.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31047 : StrictCut c31047 := physical c31047 f31047 t31047 check31047
theorem check31065 : FifthStrict.CornerKernel.rawCheck f31065 t31065 c31065.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31065 : StrictCut c31065 := physical c31065 f31065 t31065 check31065
theorem check31067 : FifthStrict.CornerKernel.rawCheck f31067 t31067 c31067.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31067 : StrictCut c31067 := physical c31067 f31067 t31067 check31067
theorem check31075 : FifthStrict.CornerKernel.rawCheck f31075 t31075 c31075.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31075 : StrictCut c31075 := physical c31075 f31075 t31075 check31075
theorem check31137 : FifthStrict.CornerKernel.rawCheck f31137 t31137 c31137.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31137 : StrictCut c31137 := physical c31137 f31137 t31137 check31137
theorem check31143 : FifthStrict.CornerKernel.rawCheck f31143 t31143 c31143.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31143 : StrictCut c31143 := physical c31143 f31143 t31143 check31143
theorem check31193 : FifthStrict.CornerKernel.rawCheck f31193 t31193 c31193.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31193 : StrictCut c31193 := physical c31193 f31193 t31193 check31193
theorem check31204 : FifthStrict.CornerKernel.rawCheck f31204 t31204 c31204.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31204 : StrictCut c31204 := physical c31204 f31204 t31204 check31204
theorem check31237 : FifthStrict.CornerKernel.rawCheck f31237 t31237 c31237.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31237 : StrictCut c31237 := physical c31237 f31237 t31237 check31237
theorem check31249 : FifthStrict.CornerKernel.rawCheck f31249 t31249 c31249.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31249 : StrictCut c31249 := physical c31249 f31249 t31249 check31249
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30750
  · exact area30852
  · exact area30959
  · exact area30975
  · exact area30996
  · exact area31014
  · exact area31022
  · exact area31046
  · exact area31047
  · exact area31065
  · exact area31067
  · exact area31075
  · exact area31137
  · exact area31143
  · exact area31193
  · exact area31204
  · exact area31237
  · exact area31249
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0743
