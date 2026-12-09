import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0442
def c7496 : Cut := ⟨7496,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19935119619296807,-16318180760227671),(-10763603109415486,-9114113268742886),(-13598483966856393,-10878787173485114),(-14846025379058353,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7496 : AnnotatedLeaf := [⟨⟨26843667820762565,[8, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5308923657019287,[0, 8, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19318257975456168,[2, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20586744584689915,[2, 10, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩]
def t7496 : CornerProof.Search := .done
def c7498 : Cut := ⟨7498,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-9310208643429882),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7498 : AnnotatedLeaf := [⟨⟨13872135218236785,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12079915857021680,[0, 2, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20088422150612498,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26017120812056971,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩]
def t7498 : CornerProof.Search := .done
def c7521 : Cut := ⟨7521,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def f7521 : AnnotatedLeaf := [⟨⟨10931980449691881,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10556325476997713,[0, 9, 2, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14674913741318592,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35894374369919747,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def t7521 : CornerProof.Search := .done
def c7529 : Cut := ⟨7529,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,7958517471031995),(0,2719696793371278),(-8879972565267777,-8610882487532389),(-2719696793371279,0),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2690900777353873,-2421810699618486)]⟩
def f7529 : AnnotatedLeaf := [⟨⟨22378270607735187,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32729384775881761,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨106745903635004,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16843192750675982,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7529 : CornerProof.Search := .done
def c7552 : Cut := ⟨7552,[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7552 : AnnotatedLeaf := [⟨⟨7534185155689339,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8258802661678400,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31734678441444651,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24529927779115545,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7552 : CornerProof.Search := .done
def c7558 : Cut := ⟨7558,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-610423658101320)]⟩
def f7558 : AnnotatedLeaf := [⟨⟨3083253296026478,[12, 0, 9, 6, 2, 1]⟩,(.rotate 5 .terminal)⟩,⟨⟨15422009830665185,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13280984948927978,[9, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨40271345962308294,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t7558 : CornerProof.Search := .done
def c7560 : Cut := ⟨7560,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-14959877098214)]⟩
def f7560 : AnnotatedLeaf := [⟨⟨16372080633201574,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨83173702897376,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23259264262438245,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32343075439390738,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t7560 : CornerProof.Search := .done
def c7563 : Cut := ⟨7563,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7563 : AnnotatedLeaf := [⟨⟨7755003274497148,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12179909663685045,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨814430307280903,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51308250792464839,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t7563 : CornerProof.Search := .done
def c7565 : Cut := ⟨7565,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7565 : AnnotatedLeaf := [⟨⟨7755003274497148,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12179909663685045,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨814430307280903,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51308250792464839,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t7565 : CornerProof.Search := .done
def c7572 : Cut := ⟨7572,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7572 : AnnotatedLeaf := [⟨⟨7755003274497148,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨12179909663685045,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨814430307280903,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨51308250792464839,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t7572 : CornerProof.Search := .done
def c7583 : Cut := ⟨7583,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7583 : AnnotatedLeaf := [⟨⟨16101011221516570,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13044264956918544,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨29515389057826750,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13396928801666070,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7583 : CornerProof.Search := .done
def c7589 : Cut := ⟨7589,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9101333854440260),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7589 : AnnotatedLeaf := [⟨⟨1012372735090304,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨3158402737309385,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34881613100282391,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33005205465245854,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7589 : CornerProof.Search := .done
def c7593 : Cut := ⟨7593,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9177931797478518),(-5439393586742557,-2719696793371279),(-2152720621883098,-532318990771729)]⟩
def f7593 : AnnotatedLeaf := [⟨⟨9343373006970651,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16168641364703014,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨590319301134362,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45955260365119908,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7593 : CornerProof.Search := .done
def c7594 : Cut := ⟨7594,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9140320615694481),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7594 : AnnotatedLeaf := [⟨⟨9760050161537879,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13176673308111436,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15897803906210011,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33223066662068608,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7594 : CornerProof.Search := .done
def c7595 : Cut := ⟨7595,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7595 : AnnotatedLeaf := [⟨⟨16101011221516570,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13044264956918544,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29515389057826750,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13396928801666070,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7595 : CornerProof.Search := .done
def c7596 : Cut := ⟨7596,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7596 : AnnotatedLeaf := [⟨⟨16101011221516570,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13044264956918544,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29515389057826750,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13396928801666070,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7596 : CornerProof.Search := .done
def c7605 : Cut := ⟨7605,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9332006786202296),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7605 : AnnotatedLeaf := [⟨⟨9760050161537879,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13176673308111436,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15897803906210011,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33223066662068608,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7605 : CornerProof.Search := .done
def c7607 : Cut := ⟨7607,[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-8341792409797002),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f7607 : AnnotatedLeaf := [⟨⟨10652927318063913,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨34774830052211627,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10009739360827111,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨16620097306825284,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t7607 : CornerProof.Search := .done
def cuts : List Cut := [c7496,c7498,c7521,c7529,c7552,c7558,c7560,c7563,c7565,c7572,c7583,c7589,c7593,c7594,c7595,c7596,c7605,c7607]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7496,t7496,c7496.box),(f7498,t7498,c7498.box),(f7521,t7521,c7521.box),(f7529,t7529,c7529.box),(f7552,t7552,c7552.box),(f7558,t7558,c7558.box),(f7560,t7560,c7560.box),(f7563,t7563,c7563.box),(f7565,t7565,c7565.box),(f7572,t7572,c7572.box),(f7583,t7583,c7583.box),(f7589,t7589,c7589.box),(f7593,t7593,c7593.box),(f7594,t7594,c7594.box),(f7595,t7595,c7595.box),(f7596,t7596,c7596.box),(f7605,t7605,c7605.box),(f7607,t7607,c7607.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7496 : FifthStrict.CornerKernel.rawCheck f7496 t7496 c7496.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7496 : StrictCut c7496 := physical c7496 f7496 t7496 check7496
theorem check7498 : FifthStrict.CornerKernel.rawCheck f7498 t7498 c7498.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7498 : StrictCut c7498 := physical c7498 f7498 t7498 check7498
theorem check7521 : FifthStrict.CornerKernel.rawCheck f7521 t7521 c7521.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7521 : StrictCut c7521 := physical c7521 f7521 t7521 check7521
theorem check7529 : FifthStrict.CornerKernel.rawCheck f7529 t7529 c7529.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7529 : StrictCut c7529 := physical c7529 f7529 t7529 check7529
theorem check7552 : FifthStrict.CornerKernel.rawCheck f7552 t7552 c7552.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7552 : StrictCut c7552 := physical c7552 f7552 t7552 check7552
theorem check7558 : FifthStrict.CornerKernel.rawCheck f7558 t7558 c7558.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7558 : StrictCut c7558 := physical c7558 f7558 t7558 check7558
theorem check7560 : FifthStrict.CornerKernel.rawCheck f7560 t7560 c7560.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7560 : StrictCut c7560 := physical c7560 f7560 t7560 check7560
theorem check7563 : FifthStrict.CornerKernel.rawCheck f7563 t7563 c7563.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7563 : StrictCut c7563 := physical c7563 f7563 t7563 check7563
theorem check7565 : FifthStrict.CornerKernel.rawCheck f7565 t7565 c7565.box = true := check_of_batch batchCheckOK 8 rfl
theorem area7565 : StrictCut c7565 := physical c7565 f7565 t7565 check7565
theorem check7572 : FifthStrict.CornerKernel.rawCheck f7572 t7572 c7572.box = true := check_of_batch batchCheckOK 9 rfl
theorem area7572 : StrictCut c7572 := physical c7572 f7572 t7572 check7572
theorem check7583 : FifthStrict.CornerKernel.rawCheck f7583 t7583 c7583.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7583 : StrictCut c7583 := physical c7583 f7583 t7583 check7583
theorem check7589 : FifthStrict.CornerKernel.rawCheck f7589 t7589 c7589.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7589 : StrictCut c7589 := physical c7589 f7589 t7589 check7589
theorem check7593 : FifthStrict.CornerKernel.rawCheck f7593 t7593 c7593.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7593 : StrictCut c7593 := physical c7593 f7593 t7593 check7593
theorem check7594 : FifthStrict.CornerKernel.rawCheck f7594 t7594 c7594.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7594 : StrictCut c7594 := physical c7594 f7594 t7594 check7594
theorem check7595 : FifthStrict.CornerKernel.rawCheck f7595 t7595 c7595.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7595 : StrictCut c7595 := physical c7595 f7595 t7595 check7595
theorem check7596 : FifthStrict.CornerKernel.rawCheck f7596 t7596 c7596.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7596 : StrictCut c7596 := physical c7596 f7596 t7596 check7596
theorem check7605 : FifthStrict.CornerKernel.rawCheck f7605 t7605 c7605.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7605 : StrictCut c7605 := physical c7605 f7605 t7605 check7605
theorem check7607 : FifthStrict.CornerKernel.rawCheck f7607 t7607 c7607.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7607 : StrictCut c7607 := physical c7607 f7607 t7607 check7607
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7496
  · exact area7498
  · exact area7521
  · exact area7529
  · exact area7552
  · exact area7558
  · exact area7560
  · exact area7563
  · exact area7565
  · exact area7572
  · exact area7583
  · exact area7589
  · exact area7593
  · exact area7594
  · exact area7595
  · exact area7596
  · exact area7605
  · exact area7607
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0442
