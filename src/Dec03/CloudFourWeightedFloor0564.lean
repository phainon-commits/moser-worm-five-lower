import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0564
def c31621 : Cut := ⟨31621,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12918559768513574),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-1314402572845843)]⟩
def f31621 : AnnotatedLeaf := [⟨⟨2170765644870045,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36878860383771809,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨14624843873582992,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18383124135703088,[0, 9, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩]
def t31621 : CornerProof.Search := .done
def c31623 : Cut := ⟨31623,[(72510936958291515,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13768465016442098,-13598483966856393),(-11032693187150874,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31623 : AnnotatedLeaf := [⟨⟨7015082609047179,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨10072093679189537,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28801954254929662,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26168463494761556,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31623 : CornerProof.Search := .done
def c31634 : Cut := ⟨31634,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-4079545190056918,-3399620991714099),(-3229080932824647,-2152720621883098)]⟩
def f31634 : AnnotatedLeaf := [⟨⟨12566722478765519,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7751980610297448,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15556855601901595,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨36182035346963371,[4, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t31634 : CornerProof.Search := .done
def c31638 : Cut := ⟨31638,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9120362823873796),(-2719696793371279,0),(-4305441243766195,-573812635722529)]⟩
def f31638 : AnnotatedLeaf := [⟨⟨42228766365054604,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7513671519122430,[6, 2, 7, 10, 1, 12, 4, 0]⟩,.terminal⟩,⟨⟨18277739327961866,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4037416825789033,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31638 : CornerProof.Search := .done
def c31646 : Cut := ⟨31646,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1099635634391739)]⟩
def f31646 : AnnotatedLeaf := [⟨⟨9290106304075557,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨33342164789365715,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨11223333441681227,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18201989502805435,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31646 : CornerProof.Search := .done
def c31672 : Cut := ⟨31672,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31672 : AnnotatedLeaf := [⟨⟨12150973507827143,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8691555647801461,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21837499765585967,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29377565116713363,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t31672 : CornerProof.Search := .done
def c31673 : Cut := ⟨31673,[(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f31673 : AnnotatedLeaf := [⟨⟨13313772667424710,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨2396941246015392,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23334216265913489,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33012663858574344,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31673 : CornerProof.Search := .done
def c31674 : Cut := ⟨31674,[(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f31674 : AnnotatedLeaf := [⟨⟨12925400237033387,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨20326823022835497,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32462029668433589,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6343341109625461,[0, 9, 6, 2, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t31674 : CornerProof.Search := .done
def c31689 : Cut := ⟨31689,[(70742377520284405,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f31689 : AnnotatedLeaf := [⟨⟨8438633204497957,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26939412907688581,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5404275309481855,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31275272616259540,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31689 : CornerProof.Search := .done
def c31698 : Cut := ⟨31698,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31698 : AnnotatedLeaf := [⟨⟨4562083232578424,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31859439743931978,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11107340109880299,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24528730951537233,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31698 : CornerProof.Search := .done
def c31701 : Cut := ⟨31701,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f31701 : AnnotatedLeaf := [⟨⟨5055886565027782,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21524910370302418,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25347495618152910,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20129301484444824,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31701 : CornerProof.Search := .done
def c31708 : Cut := ⟨31708,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,8842797190035550),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f31708 : AnnotatedLeaf := [⟨⟨41091632102840714,[6, 2, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨12392136295898845,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9678950410552052,[6, 2, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8894875228636323,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩]
def t31708 : CornerProof.Search := .done
def c31716 : Cut := ⟨31716,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-8610882487532389,-8341792409797002),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31716 : AnnotatedLeaf := [⟨⟨37464104486978788,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6734617375682241,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17122499353144350,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10736372822122555,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩]
def t31716 : CornerProof.Search := .done
def c31725 : Cut := ⟨31725,[(0,9432317002704587),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-13598483966856393),(7390812672769417,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(17210956335959,4305441243766194)]⟩
def f31725 : AnnotatedLeaf := [⟨⟨18211194518367005,[2, 10, 1, 7, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨8502460748935304,[8, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨10289444839500162,[2, 1, 11, 7, 8, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35054493931125463,[8, 5, 2, 3, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t31725 : CornerProof.Search := .done
def c31741 : Cut := ⟨31741,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f31741 : AnnotatedLeaf := [⟨⟨23699656666006873,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19902934250131572,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16923552117046572,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨11531451004742917,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31741 : CornerProof.Search := .done
def c31747 : Cut := ⟨31747,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f31747 : AnnotatedLeaf := [⟨⟨12930338356878207,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10563184927604560,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28493674674672386,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20070396078772782,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31747 : CornerProof.Search := .done
def c31748 : Cut := ⟨31748,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4862663339037431),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31748 : AnnotatedLeaf := [⟨⟨4742255243515241,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2269775373151543,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20804563738712277,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44240999682548872,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31748 : CornerProof.Search := .done
def c31751 : Cut := ⟨31751,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f31751 : AnnotatedLeaf := [⟨⟨25578223869015293,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨6964060009782351,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨6088762002609535,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33426548156520755,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31751 : CornerProof.Search := .done
def cuts : List Cut := [c31621,c31623,c31634,c31638,c31646,c31672,c31673,c31674,c31689,c31698,c31701,c31708,c31716,c31725,c31741,c31747,c31748,c31751]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31621,t31621,c31621.box),(f31623,t31623,c31623.box),(f31634,t31634,c31634.box),(f31638,t31638,c31638.box),(f31646,t31646,c31646.box),(f31672,t31672,c31672.box),(f31673,t31673,c31673.box),(f31674,t31674,c31674.box),(f31689,t31689,c31689.box),(f31698,t31698,c31698.box),(f31701,t31701,c31701.box),(f31708,t31708,c31708.box),(f31716,t31716,c31716.box),(f31725,t31725,c31725.box),(f31741,t31741,c31741.box),(f31747,t31747,c31747.box),(f31748,t31748,c31748.box),(f31751,t31751,c31751.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31621 : FifthStrict.CornerKernel.rawCheck f31621 t31621 c31621.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31621 : StrictCut c31621 := physical c31621 f31621 t31621 check31621
theorem check31623 : FifthStrict.CornerKernel.rawCheck f31623 t31623 c31623.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31623 : StrictCut c31623 := physical c31623 f31623 t31623 check31623
theorem check31634 : FifthStrict.CornerKernel.rawCheck f31634 t31634 c31634.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31634 : StrictCut c31634 := physical c31634 f31634 t31634 check31634
theorem check31638 : FifthStrict.CornerKernel.rawCheck f31638 t31638 c31638.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31638 : StrictCut c31638 := physical c31638 f31638 t31638 check31638
theorem check31646 : FifthStrict.CornerKernel.rawCheck f31646 t31646 c31646.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31646 : StrictCut c31646 := physical c31646 f31646 t31646 check31646
theorem check31672 : FifthStrict.CornerKernel.rawCheck f31672 t31672 c31672.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31672 : StrictCut c31672 := physical c31672 f31672 t31672 check31672
theorem check31673 : FifthStrict.CornerKernel.rawCheck f31673 t31673 c31673.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31673 : StrictCut c31673 := physical c31673 f31673 t31673 check31673
theorem check31674 : FifthStrict.CornerKernel.rawCheck f31674 t31674 c31674.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31674 : StrictCut c31674 := physical c31674 f31674 t31674 check31674
theorem check31689 : FifthStrict.CornerKernel.rawCheck f31689 t31689 c31689.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31689 : StrictCut c31689 := physical c31689 f31689 t31689 check31689
theorem check31698 : FifthStrict.CornerKernel.rawCheck f31698 t31698 c31698.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31698 : StrictCut c31698 := physical c31698 f31698 t31698 check31698
theorem check31701 : FifthStrict.CornerKernel.rawCheck f31701 t31701 c31701.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31701 : StrictCut c31701 := physical c31701 f31701 t31701 check31701
theorem check31708 : FifthStrict.CornerKernel.rawCheck f31708 t31708 c31708.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31708 : StrictCut c31708 := physical c31708 f31708 t31708 check31708
theorem check31716 : FifthStrict.CornerKernel.rawCheck f31716 t31716 c31716.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31716 : StrictCut c31716 := physical c31716 f31716 t31716 check31716
theorem check31725 : FifthStrict.CornerKernel.rawCheck f31725 t31725 c31725.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31725 : StrictCut c31725 := physical c31725 f31725 t31725 check31725
theorem check31741 : FifthStrict.CornerKernel.rawCheck f31741 t31741 c31741.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31741 : StrictCut c31741 := physical c31741 f31741 t31741 check31741
theorem check31747 : FifthStrict.CornerKernel.rawCheck f31747 t31747 c31747.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31747 : StrictCut c31747 := physical c31747 f31747 t31747 check31747
theorem check31748 : FifthStrict.CornerKernel.rawCheck f31748 t31748 c31748.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31748 : StrictCut c31748 := physical c31748 f31748 t31748 check31748
theorem check31751 : FifthStrict.CornerKernel.rawCheck f31751 t31751 c31751.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31751 : StrictCut c31751 := physical c31751 f31751 t31751 check31751
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31621
  · exact area31623
  · exact area31634
  · exact area31638
  · exact area31646
  · exact area31672
  · exact area31673
  · exact area31674
  · exact area31689
  · exact area31698
  · exact area31701
  · exact area31708
  · exact area31716
  · exact area31725
  · exact area31741
  · exact area31747
  · exact area31748
  · exact area31751
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0564
