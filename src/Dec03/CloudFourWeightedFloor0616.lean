import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0616
def c7509 : Cut := ⟨7509,[(61310060517579817,62489100142917890),(208579478719963542,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-1883630544147711,-1614540466412324)]⟩
def f7509 : AnnotatedLeaf := [⟨⟨7282556377188340,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨11329482071248733,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1451836438139151,[0, 7, 8, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3006242465980625,[0, 7, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨48987476685371085,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7509 : CornerProof.Search := .done
def c7532 : Cut := ⟨7532,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,5439393586742556),(1076360310941548,3229080932824645)]⟩
def f7532 : AnnotatedLeaf := [⟨⟨17763151621412644,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13982969741815095,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4626584142167511,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20118538045579898,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15566350486952785,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t7532 : CornerProof.Search := .done
def c7536 : Cut := ⟨7536,[(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7536 : AnnotatedLeaf := [⟨⟨15966978676185460,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19993654885237577,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4465628085558675,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14608699801984358,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17022632588961864,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7536 : CornerProof.Search := .done
def c7540 : Cut := ⟨7540,[(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7540 : AnnotatedLeaf := [⟨⟨15966978676185460,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19993654885237577,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4465628085558675,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14608699801984358,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17022632588961864,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7540 : CornerProof.Search := .done
def c7550 : Cut := ⟨7550,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f7550 : AnnotatedLeaf := [⟨⟨3588122378695023,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3106240893503676,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17400223028631891,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34553016492296196,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13409991244801149,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t7550 : CornerProof.Search := .done
def c7564 : Cut := ⟨7564,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7564 : AnnotatedLeaf := [⟨⟨7495230972001808,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3116763896306598,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32815336226971706,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20754517073521957,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7875745869125864,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t7564 : CornerProof.Search := .done
def c7570 : Cut := ⟨7570,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7570 : AnnotatedLeaf := [⟨⟨3682636293251943,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨34496254310010577,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2562919359203620,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6068325460113626,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨25247458615348168,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t7570 : CornerProof.Search := .done
def c7597 : Cut := ⟨7597,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7597 : AnnotatedLeaf := [⟨⟨10854358651154297,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14435566602879431,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16225649458221394,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8182936479949336,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22359082845723474,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t7597 : CornerProof.Search := .done
def c7598 : Cut := ⟨7598,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7598 : AnnotatedLeaf := [⟨⟨10854358651154297,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14435566602879431,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16225649458221394,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8182936479949336,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22359082845723474,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t7598 : CornerProof.Search := .done
def c7632 : Cut := ⟨7632,[(16506554754733027,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(10878787173485113,21757574346970226),(4305441243766194,8610882487532388),(0,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f7632 : AnnotatedLeaf := [⟨⟨225613911974207,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨395274021370006,[0, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17599260136996225,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7675025470090519,[0, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨46162420497496977,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7632 : CornerProof.Search := .done
def c7663 : Cut := ⟨7663,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10496716192617808,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f7663 : AnnotatedLeaf := [⟨⟨3279524343848214,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7998847397456750,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7554634524396101,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨11445934398255606,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨41778653373971263,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t7663 : CornerProof.Search := .done
def c7669 : Cut := ⟨7669,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f7669 : AnnotatedLeaf := [⟨⟨17718173793335502,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨884226519543796,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7104529948431486,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28778537179714896,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17572126596902254,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7669 : CornerProof.Search := .done
def c7670 : Cut := ⟨7670,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f7670 : AnnotatedLeaf := [⟨⟨8797590262128126,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1410226417311916,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨41770706574278331,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6758921681550990,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13320149102658571,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7670 : CornerProof.Search := .done
def c7683 : Cut := ⟨7683,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8010859622554503,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f7683 : AnnotatedLeaf := [⟨⟨17744668848541916,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨401261215196298,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13374866266184203,[6, 2, 10, 1, 3, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨12455334408749810,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28081463299255708,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t7683 : CornerProof.Search := .done
def c7686 : Cut := ⟨7686,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8512513783607452,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7686 : AnnotatedLeaf := [⟨⟨17744668848541916,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨401261215196298,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨13374866266184203,[6, 2, 10, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨12455334408749810,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28081463299255708,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t7686 : CornerProof.Search := .done
def c7712 : Cut := ⟨7712,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f7712 : AnnotatedLeaf := [⟨⟨14455304388429951,[2, 1, 8, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨7396401675935781,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨17073916843329785,[0, 9, 6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨32433116951575870,[6, 2, 7, 1, 8, 4, 0, 9]⟩,.terminal⟩,⟨⟨698854178656545,[9, 6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t7712 : CornerProof.Search := .done
def c7812 : Cut := ⟨7812,[(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f7812 : AnnotatedLeaf := [⟨⟨4096287523926338,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7265999919962471,[0, 9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6726156242335893,[4, 0, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨27872502501371307,[4, 7, 0, 9, 2, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨26096647850331925,[0, 9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t7812 : CornerProof.Search := .done
def c7814 : Cut := ⟨7814,[(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f7814 : AnnotatedLeaf := [⟨⟨4096287523926338,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7265999919962471,[0, 9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6726156242335893,[4, 0, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨27872502501371307,[4, 7, 0, 9, 2, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨26096647850331925,[0, 9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t7814 : CornerProof.Search := .done
def cuts : List Cut := [c7509,c7532,c7536,c7540,c7550,c7564,c7570,c7597,c7598,c7632,c7663,c7669,c7670,c7683,c7686,c7712,c7812,c7814]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7509,t7509,c7509.box),(f7532,t7532,c7532.box),(f7536,t7536,c7536.box),(f7540,t7540,c7540.box),(f7550,t7550,c7550.box),(f7564,t7564,c7564.box),(f7570,t7570,c7570.box),(f7597,t7597,c7597.box),(f7598,t7598,c7598.box),(f7632,t7632,c7632.box),(f7663,t7663,c7663.box),(f7669,t7669,c7669.box),(f7670,t7670,c7670.box),(f7683,t7683,c7683.box),(f7686,t7686,c7686.box),(f7712,t7712,c7712.box),(f7812,t7812,c7812.box),(f7814,t7814,c7814.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7509 : FifthStrict.CornerKernel.rawCheck f7509 t7509 c7509.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7509 : StrictCut c7509 := physical c7509 f7509 t7509 check7509
theorem check7532 : FifthStrict.CornerKernel.rawCheck f7532 t7532 c7532.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7532 : StrictCut c7532 := physical c7532 f7532 t7532 check7532
theorem check7536 : FifthStrict.CornerKernel.rawCheck f7536 t7536 c7536.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7536 : StrictCut c7536 := physical c7536 f7536 t7536 check7536
theorem check7540 : FifthStrict.CornerKernel.rawCheck f7540 t7540 c7540.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7540 : StrictCut c7540 := physical c7540 f7540 t7540 check7540
theorem check7550 : FifthStrict.CornerKernel.rawCheck f7550 t7550 c7550.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7550 : StrictCut c7550 := physical c7550 f7550 t7550 check7550
theorem check7564 : FifthStrict.CornerKernel.rawCheck f7564 t7564 c7564.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7564 : StrictCut c7564 := physical c7564 f7564 t7564 check7564
theorem check7570 : FifthStrict.CornerKernel.rawCheck f7570 t7570 c7570.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7570 : StrictCut c7570 := physical c7570 f7570 t7570 check7570
theorem check7597 : FifthStrict.CornerKernel.rawCheck f7597 t7597 c7597.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7597 : StrictCut c7597 := physical c7597 f7597 t7597 check7597
theorem check7598 : FifthStrict.CornerKernel.rawCheck f7598 t7598 c7598.box = true := check_of_batch batchCheckOK 8 rfl
theorem area7598 : StrictCut c7598 := physical c7598 f7598 t7598 check7598
theorem check7632 : FifthStrict.CornerKernel.rawCheck f7632 t7632 c7632.box = true := check_of_batch batchCheckOK 9 rfl
theorem area7632 : StrictCut c7632 := physical c7632 f7632 t7632 check7632
theorem check7663 : FifthStrict.CornerKernel.rawCheck f7663 t7663 c7663.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7663 : StrictCut c7663 := physical c7663 f7663 t7663 check7663
theorem check7669 : FifthStrict.CornerKernel.rawCheck f7669 t7669 c7669.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7669 : StrictCut c7669 := physical c7669 f7669 t7669 check7669
theorem check7670 : FifthStrict.CornerKernel.rawCheck f7670 t7670 c7670.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7670 : StrictCut c7670 := physical c7670 f7670 t7670 check7670
theorem check7683 : FifthStrict.CornerKernel.rawCheck f7683 t7683 c7683.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7683 : StrictCut c7683 := physical c7683 f7683 t7683 check7683
theorem check7686 : FifthStrict.CornerKernel.rawCheck f7686 t7686 c7686.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7686 : StrictCut c7686 := physical c7686 f7686 t7686 check7686
theorem check7712 : FifthStrict.CornerKernel.rawCheck f7712 t7712 c7712.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7712 : StrictCut c7712 := physical c7712 f7712 t7712 check7712
theorem check7812 : FifthStrict.CornerKernel.rawCheck f7812 t7812 c7812.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7812 : StrictCut c7812 := physical c7812 f7812 t7812 check7812
theorem check7814 : FifthStrict.CornerKernel.rawCheck f7814 t7814 c7814.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7814 : StrictCut c7814 := physical c7814 f7814 t7814 check7814
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7509
  · exact area7532
  · exact area7536
  · exact area7540
  · exact area7550
  · exact area7564
  · exact area7570
  · exact area7597
  · exact area7598
  · exact area7632
  · exact area7663
  · exact area7669
  · exact area7670
  · exact area7683
  · exact area7686
  · exact area7712
  · exact area7812
  · exact area7814
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0616
