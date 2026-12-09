import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0563
def c31570 : Cut := ⟨31570,[(64847179393594037,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-5381801554707744,-4843621399236970),(-5439393586742557,-4079545190056918),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31570 : AnnotatedLeaf := [⟨⟨16141662641207244,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16507664058028151,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12252496604988685,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27155770733703854,[2, 7, 10, 1, 8, 4, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩]
def t31570 : CornerProof.Search := .done
def c31573 : Cut := ⟨31573,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-3354292531680592,-2152720621883098)]⟩
def f31573 : AnnotatedLeaf := [⟨⟨10699051466718112,[6, 2, 1, 11, 12, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24731906680885665,[6, 2, 10, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22394514046755999,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14232121843568158,[6, 2, 7, 10, 1, 11, 12, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31573 : CornerProof.Search := .done
def c31574 : Cut := ⟨31574,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31574 : AnnotatedLeaf := [⟨⟨10699051466718112,[6, 2, 1, 11, 12, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24731906680885665,[6, 2, 10, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22394514046755999,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14232121843568158,[6, 2, 7, 10, 1, 11, 12, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t31574 : CornerProof.Search := .done
def c31576 : Cut := ⟨31576,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9124947848582430,-8610882487532389),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-3229080932824647,-1109031224078345)]⟩
def f31576 : AnnotatedLeaf := [⟨⟨35278433657409347,[6, 2, 10, 1, 5, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8600222079497857,[4, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7669667859203304,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20509270441817426,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩]
def t31576 : CornerProof.Search := .done
def c31577 : Cut := ⟨31577,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3177787455084688,-1109882944839873)]⟩
def f31577 : AnnotatedLeaf := [⟨⟨77123963474734,[2, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨7112370239903847,[0, 9, 6, 2, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31553465441619363,[2, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33314634392929990,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t31577 : CornerProof.Search := .done
def c31578 : Cut := ⟨31578,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-16998104958570491,-16658142859399081),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31578 : AnnotatedLeaf := [⟨⟨28647965475890308,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10654022532088623,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11557123312527329,[0, 9, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21198482717421675,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31578 : CornerProof.Search := .done
def c31580 : Cut := ⟨31580,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8984013282707408,-8610882487532389),(-18357953355256130,-17678029156913310),(-10225422953944712,-9771011913270849),(-5299041966803302,-2719696793371279),(-3109962524120547,-1242105027019769)]⟩
def f31580 : AnnotatedLeaf := [⟨⟨35278433657409347,[6, 2, 10, 1, 5, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8600222079497857,[4, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7669667859203304,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20509270441817426,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩]
def t31580 : CornerProof.Search := .done
def c31598 : Cut := ⟨31598,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31598 : AnnotatedLeaf := [⟨⟨7015082609047179,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10072093679189537,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28801954254929662,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26168463494761556,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31598 : CornerProof.Search := .done
def c31599 : Cut := ⟨31599,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31599 : AnnotatedLeaf := [⟨⟨7015082609047179,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10072093679189537,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28801954254929662,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26168463494761556,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31599 : CornerProof.Search := .done
def c31602 : Cut := ⟨31602,[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f31602 : AnnotatedLeaf := [⟨⟨7015082609047179,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨10072093679189537,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨28801954254929662,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26168463494761556,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31602 : CornerProof.Search := .done
def c31603 : Cut := ⟨31603,[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f31603 : AnnotatedLeaf := [⟨⟨7015082609047179,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨10072093679189537,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨28801954254929662,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26168463494761556,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31603 : CornerProof.Search := .done
def c31604 : Cut := ⟨31604,[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f31604 : AnnotatedLeaf := [⟨⟨7015082609047179,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨10072093679189537,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨28801954254929662,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26168463494761556,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31604 : CornerProof.Search := .done
def c31606 : Cut := ⟨31606,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31606 : AnnotatedLeaf := [⟨⟨35883570955134852,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21860101256614208,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨3637898896327396,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10676022929851478,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩]
def t31606 : CornerProof.Search := .done
def c31607 : Cut := ⟨31607,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31607 : AnnotatedLeaf := [⟨⟨35883570955134852,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21860101256614208,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨3637898896327396,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10676022929851478,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31607 : CornerProof.Search := .done
def c31611 : Cut := ⟨31611,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f31611 : AnnotatedLeaf := [⟨⟨3016424990629051,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨21203115999515198,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26290033951211601,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21548019096572084,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31611 : CornerProof.Search := .done
def c31612 : Cut := ⟨31612,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f31612 : AnnotatedLeaf := [⟨⟨13675712832512332,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19418396610645062,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23846021660795697,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15117462933974844,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t31612 : CornerProof.Search := .done
def c31613 : Cut := ⟨31613,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-13598483966856393,-12238635570170754),(-10162613952101552,-8610882487532389),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f31613 : AnnotatedLeaf := [⟨⟨20371083967583469,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨38644917107156301,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9575315511906725,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3466277451281439,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31613 : CornerProof.Search := .done
def c31617 : Cut := ⟨31617,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31617 : AnnotatedLeaf := [⟨⟨1074961312753302,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38726413059679015,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20906302648367962,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11349917017127655,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31617 : CornerProof.Search := .done
def cuts : List Cut := [c31570,c31573,c31574,c31576,c31577,c31578,c31580,c31598,c31599,c31602,c31603,c31604,c31606,c31607,c31611,c31612,c31613,c31617]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31570,t31570,c31570.box),(f31573,t31573,c31573.box),(f31574,t31574,c31574.box),(f31576,t31576,c31576.box),(f31577,t31577,c31577.box),(f31578,t31578,c31578.box),(f31580,t31580,c31580.box),(f31598,t31598,c31598.box),(f31599,t31599,c31599.box),(f31602,t31602,c31602.box),(f31603,t31603,c31603.box),(f31604,t31604,c31604.box),(f31606,t31606,c31606.box),(f31607,t31607,c31607.box),(f31611,t31611,c31611.box),(f31612,t31612,c31612.box),(f31613,t31613,c31613.box),(f31617,t31617,c31617.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31570 : FifthStrict.CornerKernel.rawCheck f31570 t31570 c31570.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31570 : StrictCut c31570 := physical c31570 f31570 t31570 check31570
theorem check31573 : FifthStrict.CornerKernel.rawCheck f31573 t31573 c31573.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31573 : StrictCut c31573 := physical c31573 f31573 t31573 check31573
theorem check31574 : FifthStrict.CornerKernel.rawCheck f31574 t31574 c31574.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31574 : StrictCut c31574 := physical c31574 f31574 t31574 check31574
theorem check31576 : FifthStrict.CornerKernel.rawCheck f31576 t31576 c31576.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31576 : StrictCut c31576 := physical c31576 f31576 t31576 check31576
theorem check31577 : FifthStrict.CornerKernel.rawCheck f31577 t31577 c31577.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31577 : StrictCut c31577 := physical c31577 f31577 t31577 check31577
theorem check31578 : FifthStrict.CornerKernel.rawCheck f31578 t31578 c31578.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31578 : StrictCut c31578 := physical c31578 f31578 t31578 check31578
theorem check31580 : FifthStrict.CornerKernel.rawCheck f31580 t31580 c31580.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31580 : StrictCut c31580 := physical c31580 f31580 t31580 check31580
theorem check31598 : FifthStrict.CornerKernel.rawCheck f31598 t31598 c31598.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31598 : StrictCut c31598 := physical c31598 f31598 t31598 check31598
theorem check31599 : FifthStrict.CornerKernel.rawCheck f31599 t31599 c31599.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31599 : StrictCut c31599 := physical c31599 f31599 t31599 check31599
theorem check31602 : FifthStrict.CornerKernel.rawCheck f31602 t31602 c31602.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31602 : StrictCut c31602 := physical c31602 f31602 t31602 check31602
theorem check31603 : FifthStrict.CornerKernel.rawCheck f31603 t31603 c31603.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31603 : StrictCut c31603 := physical c31603 f31603 t31603 check31603
theorem check31604 : FifthStrict.CornerKernel.rawCheck f31604 t31604 c31604.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31604 : StrictCut c31604 := physical c31604 f31604 t31604 check31604
theorem check31606 : FifthStrict.CornerKernel.rawCheck f31606 t31606 c31606.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31606 : StrictCut c31606 := physical c31606 f31606 t31606 check31606
theorem check31607 : FifthStrict.CornerKernel.rawCheck f31607 t31607 c31607.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31607 : StrictCut c31607 := physical c31607 f31607 t31607 check31607
theorem check31611 : FifthStrict.CornerKernel.rawCheck f31611 t31611 c31611.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31611 : StrictCut c31611 := physical c31611 f31611 t31611 check31611
theorem check31612 : FifthStrict.CornerKernel.rawCheck f31612 t31612 c31612.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31612 : StrictCut c31612 := physical c31612 f31612 t31612 check31612
theorem check31613 : FifthStrict.CornerKernel.rawCheck f31613 t31613 c31613.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31613 : StrictCut c31613 := physical c31613 f31613 t31613 check31613
theorem check31617 : FifthStrict.CornerKernel.rawCheck f31617 t31617 c31617.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31617 : StrictCut c31617 := physical c31617 f31617 t31617 check31617
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31570
  · exact area31573
  · exact area31574
  · exact area31576
  · exact area31577
  · exact area31578
  · exact area31580
  · exact area31598
  · exact area31599
  · exact area31602
  · exact area31603
  · exact area31604
  · exact area31606
  · exact area31607
  · exact area31611
  · exact area31612
  · exact area31613
  · exact area31617
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0563
