import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0549
def c29990 : Cut := ⟨29990,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1355685089046112)]⟩
def f29990 : AnnotatedLeaf := [⟨⟨21172209437771536,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2419268507700826,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17584766490130696,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30881349602324876,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29990 : CornerProof.Search := .done
def c29991 : Cut := ⟨29991,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7938157293193922),(-14958332363542032,-14278408165199213),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f29991 : AnnotatedLeaf := [⟨⟨5784899229745691,[4, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨44043370634030373,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2055631444655491,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨20173692729496379,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29991 : CornerProof.Search := .done
def c29994 : Cut := ⟨29994,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f29994 : AnnotatedLeaf := [⟨⟨48251296479900228,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9294599095063822,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3071479157218275,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11440219305745610,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29994 : CornerProof.Search := .done
def c29998 : Cut := ⟨29998,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f29998 : AnnotatedLeaf := [⟨⟨42833844646715002,[2, 7, 10, 1, 11, 3, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨7639715239074326,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨18384177761843111,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨3199856390295495,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t29998 : CornerProof.Search := .done
def c30004 : Cut := ⟨30004,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f30004 : AnnotatedLeaf := [⟨⟨5538657240446787,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨30327750892842086,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18075825572710858,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18115360331928203,[0, 9, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30004 : CornerProof.Search := .done
def c30005 : Cut := ⟨30005,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30005 : AnnotatedLeaf := [⟨⟨34750712770549932,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17414313314685255,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1065672872709031,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18826895079983716,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30005 : CornerProof.Search := .done
def c30013 : Cut := ⟨30013,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16998104958570491,-16318180760227671),(-8610882487532389,-8341792409797002),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f30013 : AnnotatedLeaf := [⟨⟨31676618963151016,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14160758250379168,[2, 7, 1, 11, 3, 12, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11021308098314188,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15198908726083563,[4, 0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30013 : CornerProof.Search := .done
def c30016 : Cut := ⟨30016,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30016 : AnnotatedLeaf := [⟨⟨46197305354315415,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7420545293394129,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3327243840261010,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15112499549957380,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30016 : CornerProof.Search := .done
def c30018 : Cut := ⟨30018,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30018 : AnnotatedLeaf := [⟨⟨46197305354315415,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7420545293394129,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3327243840261010,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15112499549957380,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30018 : CornerProof.Search := .done
def c30025 : Cut := ⟨30025,[(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-6119317785085377,-5439393586742557),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30025 : AnnotatedLeaf := [⟨⟨18347005608632542,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9354693966215255,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23357466129675518,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20998428333404619,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t30025 : CornerProof.Search := .done
def c30033 : Cut := ⟨30033,[(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f30033 : AnnotatedLeaf := [⟨⟨31042898147514791,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4921985911172645,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26343922275546821,[6, 2, 7, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9748787703693677,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30033 : CornerProof.Search := .done
def c30040 : Cut := ⟨30040,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,0)]⟩
def f30040 : AnnotatedLeaf := [⟨⟨20665149752851794,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11498048058474886,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨3805445996448632,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨36088950230152622,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30040 : CornerProof.Search := .done
def c30042 : Cut := ⟨30042,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12672756093083460,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30042 : AnnotatedLeaf := [⟨⟨65807750610834,[0, 9, 6, 2, 1, 11]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1730875144412673,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨55708738015979206,[0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14552173126925222,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30042 : CornerProof.Search := .done
def c30044 : Cut := ⟨30044,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]⟩
def f30044 : AnnotatedLeaf := [⟨⟨3558358848920827,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨412967908509449,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27793178835644053,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40293088444853605,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t30044 : CornerProof.Search := .done
def c30059 : Cut := ⟨30059,[(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-8159090380113836,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-6458161865649292,-5381801554707744)]⟩
def f30059 : AnnotatedLeaf := [⟨⟨16670071786926475,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26079189205948609,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14114708317538997,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15193624727513853,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30059 : CornerProof.Search := .done
def c30061 : Cut := ⟨30061,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f30061 : AnnotatedLeaf := [⟨⟨41970747390269238,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14599108849561207,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13935046167640462,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1552691630457026,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30061 : CornerProof.Search := .done
def c30062 : Cut := ⟨30062,[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f30062 : AnnotatedLeaf := [⟨⟨1575378821377371,[4, 0, 6, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨50504218230324646,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5037828648787388,[0, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14940168337438528,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩]
def t30062 : CornerProof.Search := .done
def c30081 : Cut := ⟨30081,[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f30081 : AnnotatedLeaf := [⟨⟨11032349544484905,[9, 2, 6, 10, 1, 4, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35349222426053021,[9, 6, 10, 1, 11, 7, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨24298794712087910,[9, 2, 6, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1377227355302097,[4, 12, 0, 9, 6, 1, 11]⟩,(.rotate 4 .terminal)⟩]
def t30081 : CornerProof.Search := .done
def cuts : List Cut := [c29990,c29991,c29994,c29998,c30004,c30005,c30013,c30016,c30018,c30025,c30033,c30040,c30042,c30044,c30059,c30061,c30062,c30081]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29990,t29990,c29990.box),(f29991,t29991,c29991.box),(f29994,t29994,c29994.box),(f29998,t29998,c29998.box),(f30004,t30004,c30004.box),(f30005,t30005,c30005.box),(f30013,t30013,c30013.box),(f30016,t30016,c30016.box),(f30018,t30018,c30018.box),(f30025,t30025,c30025.box),(f30033,t30033,c30033.box),(f30040,t30040,c30040.box),(f30042,t30042,c30042.box),(f30044,t30044,c30044.box),(f30059,t30059,c30059.box),(f30061,t30061,c30061.box),(f30062,t30062,c30062.box),(f30081,t30081,c30081.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29990 : FifthStrict.CornerKernel.rawCheck f29990 t29990 c29990.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29990 : StrictCut c29990 := physical c29990 f29990 t29990 check29990
theorem check29991 : FifthStrict.CornerKernel.rawCheck f29991 t29991 c29991.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29991 : StrictCut c29991 := physical c29991 f29991 t29991 check29991
theorem check29994 : FifthStrict.CornerKernel.rawCheck f29994 t29994 c29994.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29994 : StrictCut c29994 := physical c29994 f29994 t29994 check29994
theorem check29998 : FifthStrict.CornerKernel.rawCheck f29998 t29998 c29998.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29998 : StrictCut c29998 := physical c29998 f29998 t29998 check29998
theorem check30004 : FifthStrict.CornerKernel.rawCheck f30004 t30004 c30004.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30004 : StrictCut c30004 := physical c30004 f30004 t30004 check30004
theorem check30005 : FifthStrict.CornerKernel.rawCheck f30005 t30005 c30005.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30005 : StrictCut c30005 := physical c30005 f30005 t30005 check30005
theorem check30013 : FifthStrict.CornerKernel.rawCheck f30013 t30013 c30013.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30013 : StrictCut c30013 := physical c30013 f30013 t30013 check30013
theorem check30016 : FifthStrict.CornerKernel.rawCheck f30016 t30016 c30016.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30016 : StrictCut c30016 := physical c30016 f30016 t30016 check30016
theorem check30018 : FifthStrict.CornerKernel.rawCheck f30018 t30018 c30018.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30018 : StrictCut c30018 := physical c30018 f30018 t30018 check30018
theorem check30025 : FifthStrict.CornerKernel.rawCheck f30025 t30025 c30025.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30025 : StrictCut c30025 := physical c30025 f30025 t30025 check30025
theorem check30033 : FifthStrict.CornerKernel.rawCheck f30033 t30033 c30033.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30033 : StrictCut c30033 := physical c30033 f30033 t30033 check30033
theorem check30040 : FifthStrict.CornerKernel.rawCheck f30040 t30040 c30040.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30040 : StrictCut c30040 := physical c30040 f30040 t30040 check30040
theorem check30042 : FifthStrict.CornerKernel.rawCheck f30042 t30042 c30042.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30042 : StrictCut c30042 := physical c30042 f30042 t30042 check30042
theorem check30044 : FifthStrict.CornerKernel.rawCheck f30044 t30044 c30044.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30044 : StrictCut c30044 := physical c30044 f30044 t30044 check30044
theorem check30059 : FifthStrict.CornerKernel.rawCheck f30059 t30059 c30059.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30059 : StrictCut c30059 := physical c30059 f30059 t30059 check30059
theorem check30061 : FifthStrict.CornerKernel.rawCheck f30061 t30061 c30061.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30061 : StrictCut c30061 := physical c30061 f30061 t30061 check30061
theorem check30062 : FifthStrict.CornerKernel.rawCheck f30062 t30062 c30062.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30062 : StrictCut c30062 := physical c30062 f30062 t30062 check30062
theorem check30081 : FifthStrict.CornerKernel.rawCheck f30081 t30081 c30081.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30081 : StrictCut c30081 := physical c30081 f30081 t30081 check30081
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29990
  · exact area29991
  · exact area29994
  · exact area29998
  · exact area30004
  · exact area30005
  · exact area30013
  · exact area30016
  · exact area30018
  · exact area30025
  · exact area30033
  · exact area30040
  · exact area30042
  · exact area30044
  · exact area30059
  · exact area30061
  · exact area30062
  · exact area30081
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0549
