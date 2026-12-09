import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0582
def c33387 : Cut := ⟨33387,[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f33387 : AnnotatedLeaf := [⟨⟨938971050750786,[0, 9, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨28470738093971767,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24357756703100573,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18290128190104807,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33387 : CornerProof.Search := .done
def c33389 : Cut := ⟨33389,[(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f33389 : AnnotatedLeaf := [⟨⟨23615868144017508,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23836926070719093,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8623496962002262,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15981302861189072,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33389 : CornerProof.Search := .done
def c33395 : Cut := ⟨33395,[(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-8610882487532389,-7534522176590841),(-6799241983428197,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]⟩
def f33395 : AnnotatedLeaf := [⟨⟨10389757780748227,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10481225961146248,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4740022390108766,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46446587905924693,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33395 : CornerProof.Search := .done
def c33397 : Cut := ⟨33397,[(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-4079545190056918,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f33397 : AnnotatedLeaf := [⟨⟨27170119706519815,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1850333666691505,[2, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10337839790230500,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32699300874486114,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33397 : CornerProof.Search := .done
def c33398 : Cut := ⟨33398,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33398 : AnnotatedLeaf := [⟨⟨26209352556818600,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19977660569297015,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨707363172413471,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25163217739398848,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33398 : CornerProof.Search := .done
def c33404 : Cut := ⟨33404,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33404 : AnnotatedLeaf := [⟨⟨20303523992460166,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7850456672187045,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33783596854475462,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨10120016518805261,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33404 : CornerProof.Search := .done
def c33411 : Cut := ⟨33411,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(1768559438007110,3537118876014220),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f33411 : AnnotatedLeaf := [⟨⟨938971050750786,[0, 9, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨28470738093971767,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨24357756703100573,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18290128190104807,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33411 : CornerProof.Search := .done
def c33416 : Cut := ⟨33416,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-6799241983428197,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f33416 : AnnotatedLeaf := [⟨⟨10389757780748227,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10481225961146248,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4740022390108766,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46446587905924693,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33416 : CornerProof.Search := .done
def c33436 : Cut := ⟨33436,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f33436 : AnnotatedLeaf := [⟨⟨8037369755516244,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13256891411497486,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14857607196148068,[0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35905725674766136,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33436 : CornerProof.Search := .done
def c33439 : Cut := ⟨33439,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-12916323731298583,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33439 : AnnotatedLeaf := [⟨⟨16211269412356754,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20532886433062958,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10801017213679828,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24512420978828394,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33439 : CornerProof.Search := .done
def c33440 : Cut := ⟨33440,[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(-8159090380113836,0),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f33440 : AnnotatedLeaf := [⟨⟨938971050750786,[0, 9, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28470738093971767,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24357756703100573,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18290128190104807,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33440 : CornerProof.Search := .done
def c33448 : Cut := ⟨33448,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-2039772595028460,-1359848396685640),(-5381801554707744,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-339962099171410,0),(-1076360310941549,-538180155470775)]⟩
def f33448 : AnnotatedLeaf := [⟨⟨20303523992460166,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨7850456672187045,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨33783596854475462,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨10120016518805261,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33448 : CornerProof.Search := .done
def c33456 : Cut := ⟨33456,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f33456 : AnnotatedLeaf := [⟨⟨14396763646112034,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨15803236800933524,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨27452912616625425,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨14404680974256952,[0, 9, 6, 2, 7, 1, 5]⟩,.terminal⟩]
def t33456 : CornerProof.Search := .done
def c33457 : Cut := ⟨33457,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-7534522176590841,-6458161865649292),(-19037877553598949,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]⟩
def f33457 : AnnotatedLeaf := [⟨⟨24513380785980979,[9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4640643947858598,[4, 0, 9, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20047163557533449,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22856405746554908,[9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33457 : CornerProof.Search := .done
def c33468 : Cut := ⟨33468,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-13402648359795903,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f33468 : AnnotatedLeaf := [⟨⟨16770856870209880,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2944272643871389,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21659305947216190,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30683158576630475,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t33468 : CornerProof.Search := .done
def c33475 : Cut := ⟨33475,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f33475 : AnnotatedLeaf := [⟨⟨23701357321940342,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13952222752486889,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15033412074069294,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨19370601889431409,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33475 : CornerProof.Search := .done
def c33490 : Cut := ⟨33490,[(71626657239287959,71921417145622478),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9552697759606245),(-13598483966856393,-12918559768513574),(-10898148148283180,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33490 : AnnotatedLeaf := [⟨⟨1559982132704081,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22606884804584850,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨32439307019573411,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15451420081065591,[0, 9, 6, 2, 1, 12]⟩,(.rotate 4 .terminal)⟩]
def t33490 : CornerProof.Search := .done
def c33497 : Cut := ⟨33497,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33497 : AnnotatedLeaf := [⟨⟨19803163161211697,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34658390670171891,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5707636272879693,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11888403933664652,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t33497 : CornerProof.Search := .done
def cuts : List Cut := [c33387,c33389,c33395,c33397,c33398,c33404,c33411,c33416,c33436,c33439,c33440,c33448,c33456,c33457,c33468,c33475,c33490,c33497]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33387,t33387,c33387.box),(f33389,t33389,c33389.box),(f33395,t33395,c33395.box),(f33397,t33397,c33397.box),(f33398,t33398,c33398.box),(f33404,t33404,c33404.box),(f33411,t33411,c33411.box),(f33416,t33416,c33416.box),(f33436,t33436,c33436.box),(f33439,t33439,c33439.box),(f33440,t33440,c33440.box),(f33448,t33448,c33448.box),(f33456,t33456,c33456.box),(f33457,t33457,c33457.box),(f33468,t33468,c33468.box),(f33475,t33475,c33475.box),(f33490,t33490,c33490.box),(f33497,t33497,c33497.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33387 : FifthStrict.CornerKernel.rawCheck f33387 t33387 c33387.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33387 : StrictCut c33387 := physical c33387 f33387 t33387 check33387
theorem check33389 : FifthStrict.CornerKernel.rawCheck f33389 t33389 c33389.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33389 : StrictCut c33389 := physical c33389 f33389 t33389 check33389
theorem check33395 : FifthStrict.CornerKernel.rawCheck f33395 t33395 c33395.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33395 : StrictCut c33395 := physical c33395 f33395 t33395 check33395
theorem check33397 : FifthStrict.CornerKernel.rawCheck f33397 t33397 c33397.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33397 : StrictCut c33397 := physical c33397 f33397 t33397 check33397
theorem check33398 : FifthStrict.CornerKernel.rawCheck f33398 t33398 c33398.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33398 : StrictCut c33398 := physical c33398 f33398 t33398 check33398
theorem check33404 : FifthStrict.CornerKernel.rawCheck f33404 t33404 c33404.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33404 : StrictCut c33404 := physical c33404 f33404 t33404 check33404
theorem check33411 : FifthStrict.CornerKernel.rawCheck f33411 t33411 c33411.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33411 : StrictCut c33411 := physical c33411 f33411 t33411 check33411
theorem check33416 : FifthStrict.CornerKernel.rawCheck f33416 t33416 c33416.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33416 : StrictCut c33416 := physical c33416 f33416 t33416 check33416
theorem check33436 : FifthStrict.CornerKernel.rawCheck f33436 t33436 c33436.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33436 : StrictCut c33436 := physical c33436 f33436 t33436 check33436
theorem check33439 : FifthStrict.CornerKernel.rawCheck f33439 t33439 c33439.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33439 : StrictCut c33439 := physical c33439 f33439 t33439 check33439
theorem check33440 : FifthStrict.CornerKernel.rawCheck f33440 t33440 c33440.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33440 : StrictCut c33440 := physical c33440 f33440 t33440 check33440
theorem check33448 : FifthStrict.CornerKernel.rawCheck f33448 t33448 c33448.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33448 : StrictCut c33448 := physical c33448 f33448 t33448 check33448
theorem check33456 : FifthStrict.CornerKernel.rawCheck f33456 t33456 c33456.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33456 : StrictCut c33456 := physical c33456 f33456 t33456 check33456
theorem check33457 : FifthStrict.CornerKernel.rawCheck f33457 t33457 c33457.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33457 : StrictCut c33457 := physical c33457 f33457 t33457 check33457
theorem check33468 : FifthStrict.CornerKernel.rawCheck f33468 t33468 c33468.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33468 : StrictCut c33468 := physical c33468 f33468 t33468 check33468
theorem check33475 : FifthStrict.CornerKernel.rawCheck f33475 t33475 c33475.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33475 : StrictCut c33475 := physical c33475 f33475 t33475 check33475
theorem check33490 : FifthStrict.CornerKernel.rawCheck f33490 t33490 c33490.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33490 : StrictCut c33490 := physical c33490 f33490 t33490 check33490
theorem check33497 : FifthStrict.CornerKernel.rawCheck f33497 t33497 c33497.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33497 : StrictCut c33497 := physical c33497 f33497 t33497 check33497
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33387
  · exact area33389
  · exact area33395
  · exact area33397
  · exact area33398
  · exact area33404
  · exact area33411
  · exact area33416
  · exact area33436
  · exact area33439
  · exact area33440
  · exact area33448
  · exact area33456
  · exact area33457
  · exact area33468
  · exact area33475
  · exact area33490
  · exact area33497
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0582
