import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0404
def c2570 : Cut := ⟨2570,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f2570 : AnnotatedLeaf := [⟨⟨775089095536040,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16194494476522318,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨31627839327017640,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨23460171138851936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩]
def t2570 : CornerProof.Search := .done
def c2620 : Cut := ⟨2620,[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-2039772595028460),(-5381801554707744,-4560942340129938),(-849905247928525,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f2620 : AnnotatedLeaf := [⟨⟨7001427557876886,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7754875956483486,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7798021737950388,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49503268785617175,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2620 : CornerProof.Search := .done
def c2642 : Cut := ⟨2642,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]⟩
def f2642 : AnnotatedLeaf := [⟨⟨3453548913106481,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27456464983953900,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7491174994148601,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33656405146718951,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2642 : CornerProof.Search := .done
def c2643 : Cut := ⟨2643,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(2719696793371278,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f2643 : AnnotatedLeaf := [⟨⟨4014851125524928,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26812897642841301,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22906872075172906,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18322973194388800,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t2643 : CornerProof.Search := .done
def c2662 : Cut := ⟨2662,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2662 : AnnotatedLeaf := [⟨⟨12204969517836464,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨15471821891801139,[0, 9, 6, 2, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨16125818201210438,[0, 2, 10, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28254984427079892,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t2662 : CornerProof.Search := .done
def c2677 : Cut := ⟨2677,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195),(-10878787173485114,-6799241983428197),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]⟩
def f2677 : AnnotatedLeaf := [⟨⟨12576976622108110,[0, 6, 2, 7, 1, 9, 5, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6482302738436763,[0, 2, 7, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18956987120726863,[0, 6, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34041327556656198,[0, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t2677 : CornerProof.Search := .done
def c2693 : Cut := ⟨2693,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f2693 : AnnotatedLeaf := [⟨⟨27372026670281158,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13975306776977132,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19429668167153247,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11280592423516397,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2693 : CornerProof.Search := .done
def c2695 : Cut := ⟨2695,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-9539982296418325),(-5439393586742557,0),(-6458161865649292,-304266793704852)]⟩
def f2695 : AnnotatedLeaf := [⟨⟨8330928727020395,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 4 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨37000975993043298,[2, 7, 1, 5, 0, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5662826177118487,[2, 10, 1, 5, 0, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21062863140745754,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2695 : CornerProof.Search := .done
def c2713 : Cut := ⟨2713,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11898673470999344,-11558711371827934),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f2713 : AnnotatedLeaf := [⟨⟨42265739116555464,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4474739696267177,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9069016888205378,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16248098336899915,[2, 7, 10, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2713 : CornerProof.Search := .done
def c2725 : Cut := ⟨2725,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2725 : AnnotatedLeaf := [⟨⟨8164193354808412,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8526379466140199,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35272509118806709,[4, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨20094512098172613,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t2725 : CornerProof.Search := .done
def c2730 : Cut := ⟨2730,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-15674274820480687,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1339705596992261)]⟩
def f2730 : AnnotatedLeaf := [⟨⟨42482875524874317,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨6382939213850841,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9985256578283366,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13206522720919410,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t2730 : CornerProof.Search := .done
def c2733 : Cut := ⟨2733,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2733 : AnnotatedLeaf := [⟨⟨1909286074044161,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25484291077058701,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17554911299538526,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27109105587286546,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2733 : CornerProof.Search := .done
def c2735 : Cut := ⟨2735,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2735 : AnnotatedLeaf := [⟨⟨12264852825041527,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14367810832770001,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10584935512364908,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34839994867751499,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2735 : CornerProof.Search := .done
def c2737 : Cut := ⟨2737,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-12918559768513574,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2737 : AnnotatedLeaf := [⟨⟨1861663932582099,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨44106488879116039,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2780876936082087,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23308564290147709,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2737 : CornerProof.Search := .done
def c2741 : Cut := ⟨2741,[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,14148475504056880),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f2741 : AnnotatedLeaf := [⟨⟨7736512943334048,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32362002231155,[0, 6, 2, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8690661917462608,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨55598057174900122,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2741 : CornerProof.Search := .done
def c2744 : Cut := ⟨2744,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,10611356628042660),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-16318180760227671,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2744 : AnnotatedLeaf := [⟨⟨3881557835152064,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨4440714316535249,[4, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨60228969960856680,[2, 7, 1, 8, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨3506351925383940,[0, 6, 2, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2744 : CornerProof.Search := .done
def c2773 : Cut := ⟨2773,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f2773 : AnnotatedLeaf := [⟨⟨3952170166074203,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8275442921852938,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨13256605185477362,[9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46573375764523430,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t2773 : CornerProof.Search := .done
def c2779 : Cut := ⟨2779,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f2779 : AnnotatedLeaf := [⟨⟨10517445360982668,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8009248847097378,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11590812831813446,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨41940086998034442,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t2779 : CornerProof.Search := .done
def cuts : List Cut := [c2570,c2620,c2642,c2643,c2662,c2677,c2693,c2695,c2713,c2725,c2730,c2733,c2735,c2737,c2741,c2744,c2773,c2779]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2570,t2570,c2570.box),(f2620,t2620,c2620.box),(f2642,t2642,c2642.box),(f2643,t2643,c2643.box),(f2662,t2662,c2662.box),(f2677,t2677,c2677.box),(f2693,t2693,c2693.box),(f2695,t2695,c2695.box),(f2713,t2713,c2713.box),(f2725,t2725,c2725.box),(f2730,t2730,c2730.box),(f2733,t2733,c2733.box),(f2735,t2735,c2735.box),(f2737,t2737,c2737.box),(f2741,t2741,c2741.box),(f2744,t2744,c2744.box),(f2773,t2773,c2773.box),(f2779,t2779,c2779.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2570 : FifthStrict.CornerKernel.rawCheck f2570 t2570 c2570.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2570 : StrictCut c2570 := physical c2570 f2570 t2570 check2570
theorem check2620 : FifthStrict.CornerKernel.rawCheck f2620 t2620 c2620.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2620 : StrictCut c2620 := physical c2620 f2620 t2620 check2620
theorem check2642 : FifthStrict.CornerKernel.rawCheck f2642 t2642 c2642.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2642 : StrictCut c2642 := physical c2642 f2642 t2642 check2642
theorem check2643 : FifthStrict.CornerKernel.rawCheck f2643 t2643 c2643.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2643 : StrictCut c2643 := physical c2643 f2643 t2643 check2643
theorem check2662 : FifthStrict.CornerKernel.rawCheck f2662 t2662 c2662.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2662 : StrictCut c2662 := physical c2662 f2662 t2662 check2662
theorem check2677 : FifthStrict.CornerKernel.rawCheck f2677 t2677 c2677.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2677 : StrictCut c2677 := physical c2677 f2677 t2677 check2677
theorem check2693 : FifthStrict.CornerKernel.rawCheck f2693 t2693 c2693.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2693 : StrictCut c2693 := physical c2693 f2693 t2693 check2693
theorem check2695 : FifthStrict.CornerKernel.rawCheck f2695 t2695 c2695.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2695 : StrictCut c2695 := physical c2695 f2695 t2695 check2695
theorem check2713 : FifthStrict.CornerKernel.rawCheck f2713 t2713 c2713.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2713 : StrictCut c2713 := physical c2713 f2713 t2713 check2713
theorem check2725 : FifthStrict.CornerKernel.rawCheck f2725 t2725 c2725.box = true := check_of_batch batchCheckOK 9 rfl
theorem area2725 : StrictCut c2725 := physical c2725 f2725 t2725 check2725
theorem check2730 : FifthStrict.CornerKernel.rawCheck f2730 t2730 c2730.box = true := check_of_batch batchCheckOK 10 rfl
theorem area2730 : StrictCut c2730 := physical c2730 f2730 t2730 check2730
theorem check2733 : FifthStrict.CornerKernel.rawCheck f2733 t2733 c2733.box = true := check_of_batch batchCheckOK 11 rfl
theorem area2733 : StrictCut c2733 := physical c2733 f2733 t2733 check2733
theorem check2735 : FifthStrict.CornerKernel.rawCheck f2735 t2735 c2735.box = true := check_of_batch batchCheckOK 12 rfl
theorem area2735 : StrictCut c2735 := physical c2735 f2735 t2735 check2735
theorem check2737 : FifthStrict.CornerKernel.rawCheck f2737 t2737 c2737.box = true := check_of_batch batchCheckOK 13 rfl
theorem area2737 : StrictCut c2737 := physical c2737 f2737 t2737 check2737
theorem check2741 : FifthStrict.CornerKernel.rawCheck f2741 t2741 c2741.box = true := check_of_batch batchCheckOK 14 rfl
theorem area2741 : StrictCut c2741 := physical c2741 f2741 t2741 check2741
theorem check2744 : FifthStrict.CornerKernel.rawCheck f2744 t2744 c2744.box = true := check_of_batch batchCheckOK 15 rfl
theorem area2744 : StrictCut c2744 := physical c2744 f2744 t2744 check2744
theorem check2773 : FifthStrict.CornerKernel.rawCheck f2773 t2773 c2773.box = true := check_of_batch batchCheckOK 16 rfl
theorem area2773 : StrictCut c2773 := physical c2773 f2773 t2773 check2773
theorem check2779 : FifthStrict.CornerKernel.rawCheck f2779 t2779 c2779.box = true := check_of_batch batchCheckOK 17 rfl
theorem area2779 : StrictCut c2779 := physical c2779 f2779 t2779 check2779
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2570
  · exact area2620
  · exact area2642
  · exact area2643
  · exact area2662
  · exact area2677
  · exact area2693
  · exact area2695
  · exact area2713
  · exact area2725
  · exact area2730
  · exact area2733
  · exact area2735
  · exact area2737
  · exact area2741
  · exact area2744
  · exact area2773
  · exact area2779
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0404
