import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0479
def c13386 : Cut := ⟨13386,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f13386 : AnnotatedLeaf := [⟨⟨12372700921634935,[2, 10, 1, 11, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨20365045777746956,[2, 10, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨18282992903027984,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨21036854435518059,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩]
def t13386 : CornerProof.Search := .done
def c13389 : Cut := ⟨13389,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11444016308605845),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f13389 : AnnotatedLeaf := [⟨⟨7592013695873984,[9, 2, 1, 8, 5, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨21224011375119037,[5, 0, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22197239039394247,[4, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21044329927540666,[4, 0, 9, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t13389 : CornerProof.Search := .done
def c13405 : Cut := ⟨13405,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f13405 : AnnotatedLeaf := [⟨⟨25837599836920203,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26049923878821233,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3128870436796099,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17041199885390399,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13405 : CornerProof.Search := .done
def c13406 : Cut := ⟨13406,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f13406 : AnnotatedLeaf := [⟨⟨31418238958695410,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14802289503151584,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12776919655944006,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13060145920136934,[2, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t13406 : CornerProof.Search := .done
def c13412 : Cut := ⟨13412,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13412 : AnnotatedLeaf := [⟨⟨32821422859882495,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17103844235631182,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1049981466916143,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21082345475498113,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t13412 : CornerProof.Search := .done
def c13418 : Cut := ⟨13418,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13418 : AnnotatedLeaf := [⟨⟨31055451774332398,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22054136886835731,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5706226964747863,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13241778412011941,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t13418 : CornerProof.Search := .done
def c13430 : Cut := ⟨13430,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]⟩
def f13430 : AnnotatedLeaf := [⟨⟨23675716515494431,[0, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22739665742857220,[0, 6, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5878213165506461,[2, 7, 12, 1, 4, 10, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19763998614069822,[2, 7, 1, 9, 4, 10, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t13430 : CornerProof.Search := .done
def c13435 : Cut := ⟨13435,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f13435 : AnnotatedLeaf := [⟨⟨22294162389900732,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6785518218326905,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨22996532330627983,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨19981381099072314,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t13435 : CornerProof.Search := .done
def c13444 : Cut := ⟨13444,[(66026219018932111,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f13444 : AnnotatedLeaf := [⟨⟨26513097339102889,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13415579022988414,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1555435657248276,[2, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨30573482018588355,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13444 : CornerProof.Search := .done
def c13445 : Cut := ⟨13445,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f13445 : AnnotatedLeaf := [⟨⟨33101514225628515,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3964731822315085,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6442333543985398,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28549014445998936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13445 : CornerProof.Search := .done
def c13452 : Cut := ⟨13452,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13452 : AnnotatedLeaf := [⟨⟨11275937059320046,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25550963853600805,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨693402228340640,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34537290896666444,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13452 : CornerProof.Search := .done
def c13466 : Cut := ⟨13466,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13466 : AnnotatedLeaf := [⟨⟨15055194178086843,[0, 6, 2, 10, 1, 11, 8, 12, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1192014624061882,[4, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43712459003375387,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12097926232403822,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t13466 : CornerProof.Search := .done
def c13476 : Cut := ⟨13476,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f13476 : AnnotatedLeaf := [⟨⟨20835040014542501,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9065612175952698,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨30464115050434336,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11692826796998400,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t13476 : CornerProof.Search := .done
def c13486 : Cut := ⟨13486,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9003444333515675),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13486 : AnnotatedLeaf := [⟨⟨7104610357601903,[6, 2, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22151650411234626,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7566929791279021,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35234403477812384,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩]
def t13486 : CornerProof.Search := .done
def c13487 : Cut := ⟨13487,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13487 : AnnotatedLeaf := [⟨⟨5997011500374855,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨27101165083697513,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4652223535815122,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34307193918040444,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t13487 : CornerProof.Search := .done
def c13500 : Cut := ⟨13500,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13500 : AnnotatedLeaf := [⟨⟨11247254689404374,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14142149866961273,[0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨5361677526017612,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41306511955544676,[4, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t13500 : CornerProof.Search := .done
def c13502 : Cut := ⟨13502,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]⟩
def f13502 : AnnotatedLeaf := [⟨⟨11247254689404374,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14142149866961273,[0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨5361677526017612,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41306511955544676,[4, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t13502 : CornerProof.Search := .done
def c15228 : Cut := ⟨15228,[(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15228 : AnnotatedLeaf := [⟨⟨27969461658826765,[2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨19987995553859432,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨386621634103582,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23713515191138155,[0, 6, 2, 1, 5]⟩,.terminal⟩]
def t15228 : CornerProof.Search := .done
def cuts : List Cut := [c13386,c13389,c13405,c13406,c13412,c13418,c13430,c13435,c13444,c13445,c13452,c13466,c13476,c13486,c13487,c13500,c13502,c15228]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13386,t13386,c13386.box),(f13389,t13389,c13389.box),(f13405,t13405,c13405.box),(f13406,t13406,c13406.box),(f13412,t13412,c13412.box),(f13418,t13418,c13418.box),(f13430,t13430,c13430.box),(f13435,t13435,c13435.box),(f13444,t13444,c13444.box),(f13445,t13445,c13445.box),(f13452,t13452,c13452.box),(f13466,t13466,c13466.box),(f13476,t13476,c13476.box),(f13486,t13486,c13486.box),(f13487,t13487,c13487.box),(f13500,t13500,c13500.box),(f13502,t13502,c13502.box),(f15228,t15228,c15228.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13386 : FifthStrict.CornerKernel.rawCheck f13386 t13386 c13386.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13386 : StrictCut c13386 := physical c13386 f13386 t13386 check13386
theorem check13389 : FifthStrict.CornerKernel.rawCheck f13389 t13389 c13389.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13389 : StrictCut c13389 := physical c13389 f13389 t13389 check13389
theorem check13405 : FifthStrict.CornerKernel.rawCheck f13405 t13405 c13405.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13405 : StrictCut c13405 := physical c13405 f13405 t13405 check13405
theorem check13406 : FifthStrict.CornerKernel.rawCheck f13406 t13406 c13406.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13406 : StrictCut c13406 := physical c13406 f13406 t13406 check13406
theorem check13412 : FifthStrict.CornerKernel.rawCheck f13412 t13412 c13412.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13412 : StrictCut c13412 := physical c13412 f13412 t13412 check13412
theorem check13418 : FifthStrict.CornerKernel.rawCheck f13418 t13418 c13418.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13418 : StrictCut c13418 := physical c13418 f13418 t13418 check13418
theorem check13430 : FifthStrict.CornerKernel.rawCheck f13430 t13430 c13430.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13430 : StrictCut c13430 := physical c13430 f13430 t13430 check13430
theorem check13435 : FifthStrict.CornerKernel.rawCheck f13435 t13435 c13435.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13435 : StrictCut c13435 := physical c13435 f13435 t13435 check13435
theorem check13444 : FifthStrict.CornerKernel.rawCheck f13444 t13444 c13444.box = true := check_of_batch batchCheckOK 8 rfl
theorem area13444 : StrictCut c13444 := physical c13444 f13444 t13444 check13444
theorem check13445 : FifthStrict.CornerKernel.rawCheck f13445 t13445 c13445.box = true := check_of_batch batchCheckOK 9 rfl
theorem area13445 : StrictCut c13445 := physical c13445 f13445 t13445 check13445
theorem check13452 : FifthStrict.CornerKernel.rawCheck f13452 t13452 c13452.box = true := check_of_batch batchCheckOK 10 rfl
theorem area13452 : StrictCut c13452 := physical c13452 f13452 t13452 check13452
theorem check13466 : FifthStrict.CornerKernel.rawCheck f13466 t13466 c13466.box = true := check_of_batch batchCheckOK 11 rfl
theorem area13466 : StrictCut c13466 := physical c13466 f13466 t13466 check13466
theorem check13476 : FifthStrict.CornerKernel.rawCheck f13476 t13476 c13476.box = true := check_of_batch batchCheckOK 12 rfl
theorem area13476 : StrictCut c13476 := physical c13476 f13476 t13476 check13476
theorem check13486 : FifthStrict.CornerKernel.rawCheck f13486 t13486 c13486.box = true := check_of_batch batchCheckOK 13 rfl
theorem area13486 : StrictCut c13486 := physical c13486 f13486 t13486 check13486
theorem check13487 : FifthStrict.CornerKernel.rawCheck f13487 t13487 c13487.box = true := check_of_batch batchCheckOK 14 rfl
theorem area13487 : StrictCut c13487 := physical c13487 f13487 t13487 check13487
theorem check13500 : FifthStrict.CornerKernel.rawCheck f13500 t13500 c13500.box = true := check_of_batch batchCheckOK 15 rfl
theorem area13500 : StrictCut c13500 := physical c13500 f13500 t13500 check13500
theorem check13502 : FifthStrict.CornerKernel.rawCheck f13502 t13502 c13502.box = true := check_of_batch batchCheckOK 16 rfl
theorem area13502 : StrictCut c13502 := physical c13502 f13502 t13502 check13502
theorem check15228 : FifthStrict.CornerKernel.rawCheck f15228 t15228 c15228.box = true := check_of_batch batchCheckOK 17 rfl
theorem area15228 : StrictCut c15228 := physical c15228 f15228 t15228 check15228
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13386
  · exact area13389
  · exact area13405
  · exact area13406
  · exact area13412
  · exact area13418
  · exact area13430
  · exact area13435
  · exact area13444
  · exact area13445
  · exact area13452
  · exact area13466
  · exact area13476
  · exact area13486
  · exact area13487
  · exact area13500
  · exact area13502
  · exact area15228
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0479
