import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0585
def c33742 : Cut := ⟨33742,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(5305678314021330,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f33742 : AnnotatedLeaf := [⟨⟨3464082724548510,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11387714683965062,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34058183663382848,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23147612966031515,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33742 : CornerProof.Search := .done
def c33748 : Cut := ⟨33748,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1614540466412324)]⟩
def f33748 : AnnotatedLeaf := [⟨⟨7006642870360569,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨34646188330481523,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15464781921449406,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14939980915636436,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33748 : CornerProof.Search := .done
def c33750 : Cut := ⟨33750,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1076360310941549)]⟩
def f33750 : AnnotatedLeaf := [⟨⟨8331459927272714,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15634596522496483,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨23644808635510961,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24446728952647776,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33750 : CornerProof.Search := .done
def c33756 : Cut := ⟨33756,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33756 : AnnotatedLeaf := [⟨⟨31498411021314599,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6521274164427030,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9241250904271123,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24796657947915181,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33756 : CornerProof.Search := .done
def c33758 : Cut := ⟨33758,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(5305678314021330,10611356628042660),(1359848396685639,2719696793371278),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f33758 : AnnotatedLeaf := [⟨⟨1750506012660083,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5750666612373311,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34803284189720154,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29753137223174387,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33758 : CornerProof.Search := .done
def c33764 : Cut := ⟨33764,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-12541340335380848,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33764 : AnnotatedLeaf := [⟨⟨5289998018175601,[0, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29074403470328270,[2, 7, 10, 1, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9723645934693927,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27969546614730136,[2, 7, 10, 1, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33764 : CornerProof.Search := .done
def c33773 : Cut := ⟨33773,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-679924198342820,0),(-2690900777353873,-1614540466412324)]⟩
def f33773 : AnnotatedLeaf := [⟨⟨8331459927272714,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15634596522496483,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨23644808635510961,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24446728952647776,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33773 : CornerProof.Search := .done
def c33775 : Cut := ⟨33775,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33775 : AnnotatedLeaf := [⟨⟨13452801742282992,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10259672865139660,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7791460821955640,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40553658608549641,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33775 : CornerProof.Search := .done
def c33776 : Cut := ⟨33776,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(-9149062643003164,-8610882487532389),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(679924198342819,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33776 : AnnotatedLeaf := [⟨⟨7594810964082523,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨9708411806392805,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28356827503761571,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26397543763691035,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33776 : CornerProof.Search := .done
def c33777 : Cut := ⟨33777,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(4759469388399736,4929450437985441),(-9687242798473938,-9149062643003164),(-424952623964263,-339962099171410),(-11032693187150874,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]⟩
def f33777 : AnnotatedLeaf := [⟨⟨34497356866320934,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10741947125534161,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2511753130100060,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24306536915972778,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33777 : CornerProof.Search := .done
def c33778 : Cut := ⟨33778,[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(0,1076360310941548)]⟩
def f33778 : AnnotatedLeaf := [⟨⟨1921192798825395,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27101855512462420,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9287375033031144,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33747170693608976,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t33778 : CornerProof.Search := .done
def c33779 : Cut := ⟨33779,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33779 : AnnotatedLeaf := [⟨⟨19779229479999983,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30231335742445526,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9655584861338540,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12391443954143885,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33779 : CornerProof.Search := .done
def c33781 : Cut := ⟨33781,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-672930738625461)]⟩
def f33781 : AnnotatedLeaf := [⟨⟨7383343103130508,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨10846525608693520,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22469982032192166,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31357743293911740,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33781 : CornerProof.Search := .done
def c33782 : Cut := ⟨33782,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33782 : AnnotatedLeaf := [⟨⟨34497356866320934,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10741947125534161,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2511753130100060,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24306536915972778,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33782 : CornerProof.Search := .done
def c33783 : Cut := ⟨33783,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33783 : AnnotatedLeaf := [⟨⟨7594810964082523,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨9708411806392805,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28356827503761571,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26397543763691035,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33783 : CornerProof.Search := .done
def c33784 : Cut := ⟨33784,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33784 : AnnotatedLeaf := [⟨⟨9994268677454501,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47866182867124671,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1867476960946663,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12329665532402099,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t33784 : CornerProof.Search := .done
def c33789 : Cut := ⟨33789,[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33789 : AnnotatedLeaf := [⟨⟨23596152465712790,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6865728840899848,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20387289668796089,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21208423062519207,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33789 : CornerProof.Search := .done
def c33808 : Cut := ⟨33808,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33808 : AnnotatedLeaf := [⟨⟨27104343057619454,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11187508916753851,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27742074813841160,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6023667249713469,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t33808 : CornerProof.Search := .done
def cuts : List Cut := [c33742,c33748,c33750,c33756,c33758,c33764,c33773,c33775,c33776,c33777,c33778,c33779,c33781,c33782,c33783,c33784,c33789,c33808]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33742,t33742,c33742.box),(f33748,t33748,c33748.box),(f33750,t33750,c33750.box),(f33756,t33756,c33756.box),(f33758,t33758,c33758.box),(f33764,t33764,c33764.box),(f33773,t33773,c33773.box),(f33775,t33775,c33775.box),(f33776,t33776,c33776.box),(f33777,t33777,c33777.box),(f33778,t33778,c33778.box),(f33779,t33779,c33779.box),(f33781,t33781,c33781.box),(f33782,t33782,c33782.box),(f33783,t33783,c33783.box),(f33784,t33784,c33784.box),(f33789,t33789,c33789.box),(f33808,t33808,c33808.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33742 : FifthStrict.CornerKernel.rawCheck f33742 t33742 c33742.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33742 : StrictCut c33742 := physical c33742 f33742 t33742 check33742
theorem check33748 : FifthStrict.CornerKernel.rawCheck f33748 t33748 c33748.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33748 : StrictCut c33748 := physical c33748 f33748 t33748 check33748
theorem check33750 : FifthStrict.CornerKernel.rawCheck f33750 t33750 c33750.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33750 : StrictCut c33750 := physical c33750 f33750 t33750 check33750
theorem check33756 : FifthStrict.CornerKernel.rawCheck f33756 t33756 c33756.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33756 : StrictCut c33756 := physical c33756 f33756 t33756 check33756
theorem check33758 : FifthStrict.CornerKernel.rawCheck f33758 t33758 c33758.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33758 : StrictCut c33758 := physical c33758 f33758 t33758 check33758
theorem check33764 : FifthStrict.CornerKernel.rawCheck f33764 t33764 c33764.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33764 : StrictCut c33764 := physical c33764 f33764 t33764 check33764
theorem check33773 : FifthStrict.CornerKernel.rawCheck f33773 t33773 c33773.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33773 : StrictCut c33773 := physical c33773 f33773 t33773 check33773
theorem check33775 : FifthStrict.CornerKernel.rawCheck f33775 t33775 c33775.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33775 : StrictCut c33775 := physical c33775 f33775 t33775 check33775
theorem check33776 : FifthStrict.CornerKernel.rawCheck f33776 t33776 c33776.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33776 : StrictCut c33776 := physical c33776 f33776 t33776 check33776
theorem check33777 : FifthStrict.CornerKernel.rawCheck f33777 t33777 c33777.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33777 : StrictCut c33777 := physical c33777 f33777 t33777 check33777
theorem check33778 : FifthStrict.CornerKernel.rawCheck f33778 t33778 c33778.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33778 : StrictCut c33778 := physical c33778 f33778 t33778 check33778
theorem check33779 : FifthStrict.CornerKernel.rawCheck f33779 t33779 c33779.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33779 : StrictCut c33779 := physical c33779 f33779 t33779 check33779
theorem check33781 : FifthStrict.CornerKernel.rawCheck f33781 t33781 c33781.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33781 : StrictCut c33781 := physical c33781 f33781 t33781 check33781
theorem check33782 : FifthStrict.CornerKernel.rawCheck f33782 t33782 c33782.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33782 : StrictCut c33782 := physical c33782 f33782 t33782 check33782
theorem check33783 : FifthStrict.CornerKernel.rawCheck f33783 t33783 c33783.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33783 : StrictCut c33783 := physical c33783 f33783 t33783 check33783
theorem check33784 : FifthStrict.CornerKernel.rawCheck f33784 t33784 c33784.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33784 : StrictCut c33784 := physical c33784 f33784 t33784 check33784
theorem check33789 : FifthStrict.CornerKernel.rawCheck f33789 t33789 c33789.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33789 : StrictCut c33789 := physical c33789 f33789 t33789 check33789
theorem check33808 : FifthStrict.CornerKernel.rawCheck f33808 t33808 c33808.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33808 : StrictCut c33808 := physical c33808 f33808 t33808 check33808
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33742
  · exact area33748
  · exact area33750
  · exact area33756
  · exact area33758
  · exact area33764
  · exact area33773
  · exact area33775
  · exact area33776
  · exact area33777
  · exact area33778
  · exact area33779
  · exact area33781
  · exact area33782
  · exact area33783
  · exact area33784
  · exact area33789
  · exact area33808
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0585
