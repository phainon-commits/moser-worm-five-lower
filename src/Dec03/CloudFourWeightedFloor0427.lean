import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0427
def c5395 : Cut := ⟨5395,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5395 : AnnotatedLeaf := [⟨⟨26681449098933402,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14848542134645314,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24665217161430781,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5862385642918436,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5395 : CornerProof.Search := .done
def c5416 : Cut := ⟨5416,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f5416 : AnnotatedLeaf := [⟨⟨32670567116229956,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3898175469258715,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9123468722349613,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26365382730089651,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5416 : CornerProof.Search := .done
def c5425 : Cut := ⟨5425,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f5425 : AnnotatedLeaf := [⟨⟨28155279963279290,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31861313785978276,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨2426292970198019,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9614707318472349,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5425 : CornerProof.Search := .done
def c5430 : Cut := ⟨5430,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f5430 : AnnotatedLeaf := [⟨⟨32670567116229956,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3898175469258715,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9123468722349613,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26365382730089651,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5430 : CornerProof.Search := .done
def c5453 : Cut := ⟨5453,[(70742377520284405,75458536021636699),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9283607681870858,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f5453 : AnnotatedLeaf := [⟨⟨9264793263923568,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨34419043050293208,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20488950251847054,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7884807471864104,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5453 : CornerProof.Search := .done
def c5495 : Cut := ⟨5495,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f5495 : AnnotatedLeaf := [⟨⟨14345075004526372,[0, 2, 7, 10, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26188514915565359,[0, 9, 2, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5990084597862978,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25533919519973225,[0, 9, 2, 10, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5495 : CornerProof.Search := .done
def c5496 : Cut := ⟨5496,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f5496 : AnnotatedLeaf := [⟨⟨3120927891614196,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32703253482395130,[0, 9, 6, 2, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22716473956874992,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13516938707043616,[0, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t5496 : CornerProof.Search := .done
def c5497 : Cut := ⟨5497,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f5497 : AnnotatedLeaf := [⟨⟨16287301631224220,[0, 9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21554389081490650,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28083576388200870,[0, 9, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6132326937012194,[0, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t5497 : CornerProof.Search := .done
def c5507 : Cut := ⟨5507,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f5507 : AnnotatedLeaf := [⟨⟨40502545274794777,[0, 2, 7, 10, 3, 4, 5, 12]⟩,.terminal⟩,⟨⟨4085847527375459,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨9504611889636086,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17964589346121612,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5507 : CornerProof.Search := .done
def c5509 : Cut := ⟨5509,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f5509 : AnnotatedLeaf := [⟨⟨40502545274794777,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4085847527375459,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9504611889636086,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17964589346121612,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5509 : CornerProof.Search := .done
def c5510 : Cut := ⟨5510,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f5510 : AnnotatedLeaf := [⟨⟨40502545274794777,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4085847527375459,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9504611889636086,[0, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17964589346121612,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t5510 : CornerProof.Search := .done
def c5523 : Cut := ⟨5523,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5523 : AnnotatedLeaf := [⟨⟨29238551419361161,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨6414095915120620,[12, 0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨33930595999294097,[6, 2, 7, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2474350704152055,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t5523 : CornerProof.Search := .done
def c5531 : Cut := ⟨5531,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-102286475312779)]⟩
def f5531 : AnnotatedLeaf := [⟨⟨22698610568366140,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46160797158123317,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1495664747684943,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨1702521563753534,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5531 : CornerProof.Search := .done
def c5537 : Cut := ⟨5537,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5537 : AnnotatedLeaf := [⟨⟨18914211157789551,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9933773012610335,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31795419422073600,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11414190445454447,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t5537 : CornerProof.Search := .done
def c5540 : Cut := ⟨5540,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f5540 : AnnotatedLeaf := [⟨⟨18914211157789551,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9933773012610335,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31795419422073600,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11414190445454447,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t5540 : CornerProof.Search := .done
def c5547 : Cut := ⟨5547,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5547 : AnnotatedLeaf := [⟨⟨11090134834986929,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩,⟨⟨8963625451165504,[12, 0, 6, 2, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨3839169739286471,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48164664012489030,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t5547 : CornerProof.Search := .done
def c5558 : Cut := ⟨5558,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5558 : AnnotatedLeaf := [⟨⟨3466205469211273,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22259142038910329,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨590174753600721,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨45742071776205610,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5558 : CornerProof.Search := .done
def c5567 : Cut := ⟨5567,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5567 : AnnotatedLeaf := [⟨⟨4898297332498661,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8622121238416889,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44306411332631088,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14230764134381295,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t5567 : CornerProof.Search := .done
def cuts : List Cut := [c5395,c5416,c5425,c5430,c5453,c5495,c5496,c5497,c5507,c5509,c5510,c5523,c5531,c5537,c5540,c5547,c5558,c5567]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5395,t5395,c5395.box),(f5416,t5416,c5416.box),(f5425,t5425,c5425.box),(f5430,t5430,c5430.box),(f5453,t5453,c5453.box),(f5495,t5495,c5495.box),(f5496,t5496,c5496.box),(f5497,t5497,c5497.box),(f5507,t5507,c5507.box),(f5509,t5509,c5509.box),(f5510,t5510,c5510.box),(f5523,t5523,c5523.box),(f5531,t5531,c5531.box),(f5537,t5537,c5537.box),(f5540,t5540,c5540.box),(f5547,t5547,c5547.box),(f5558,t5558,c5558.box),(f5567,t5567,c5567.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5395 : FifthStrict.CornerKernel.rawCheck f5395 t5395 c5395.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5395 : StrictCut c5395 := physical c5395 f5395 t5395 check5395
theorem check5416 : FifthStrict.CornerKernel.rawCheck f5416 t5416 c5416.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5416 : StrictCut c5416 := physical c5416 f5416 t5416 check5416
theorem check5425 : FifthStrict.CornerKernel.rawCheck f5425 t5425 c5425.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5425 : StrictCut c5425 := physical c5425 f5425 t5425 check5425
theorem check5430 : FifthStrict.CornerKernel.rawCheck f5430 t5430 c5430.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5430 : StrictCut c5430 := physical c5430 f5430 t5430 check5430
theorem check5453 : FifthStrict.CornerKernel.rawCheck f5453 t5453 c5453.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5453 : StrictCut c5453 := physical c5453 f5453 t5453 check5453
theorem check5495 : FifthStrict.CornerKernel.rawCheck f5495 t5495 c5495.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5495 : StrictCut c5495 := physical c5495 f5495 t5495 check5495
theorem check5496 : FifthStrict.CornerKernel.rawCheck f5496 t5496 c5496.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5496 : StrictCut c5496 := physical c5496 f5496 t5496 check5496
theorem check5497 : FifthStrict.CornerKernel.rawCheck f5497 t5497 c5497.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5497 : StrictCut c5497 := physical c5497 f5497 t5497 check5497
theorem check5507 : FifthStrict.CornerKernel.rawCheck f5507 t5507 c5507.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5507 : StrictCut c5507 := physical c5507 f5507 t5507 check5507
theorem check5509 : FifthStrict.CornerKernel.rawCheck f5509 t5509 c5509.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5509 : StrictCut c5509 := physical c5509 f5509 t5509 check5509
theorem check5510 : FifthStrict.CornerKernel.rawCheck f5510 t5510 c5510.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5510 : StrictCut c5510 := physical c5510 f5510 t5510 check5510
theorem check5523 : FifthStrict.CornerKernel.rawCheck f5523 t5523 c5523.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5523 : StrictCut c5523 := physical c5523 f5523 t5523 check5523
theorem check5531 : FifthStrict.CornerKernel.rawCheck f5531 t5531 c5531.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5531 : StrictCut c5531 := physical c5531 f5531 t5531 check5531
theorem check5537 : FifthStrict.CornerKernel.rawCheck f5537 t5537 c5537.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5537 : StrictCut c5537 := physical c5537 f5537 t5537 check5537
theorem check5540 : FifthStrict.CornerKernel.rawCheck f5540 t5540 c5540.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5540 : StrictCut c5540 := physical c5540 f5540 t5540 check5540
theorem check5547 : FifthStrict.CornerKernel.rawCheck f5547 t5547 c5547.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5547 : StrictCut c5547 := physical c5547 f5547 t5547 check5547
theorem check5558 : FifthStrict.CornerKernel.rawCheck f5558 t5558 c5558.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5558 : StrictCut c5558 := physical c5558 f5558 t5558 check5558
theorem check5567 : FifthStrict.CornerKernel.rawCheck f5567 t5567 c5567.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5567 : StrictCut c5567 := physical c5567 f5567 t5567 check5567
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5395
  · exact area5416
  · exact area5425
  · exact area5430
  · exact area5453
  · exact area5495
  · exact area5496
  · exact area5497
  · exact area5507
  · exact area5509
  · exact area5510
  · exact area5523
  · exact area5531
  · exact area5537
  · exact area5540
  · exact area5547
  · exact area5558
  · exact area5567
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0427
