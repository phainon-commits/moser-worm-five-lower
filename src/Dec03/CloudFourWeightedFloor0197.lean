import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0197
def c2887 : Cut := ⟨2887,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195)]⟩
def f2887 : AnnotatedLeaf := [⟨⟨18155213027405338,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10387481275569545,[0, 6, 2, 10, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨43514899734953051,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t2887 : CornerProof.Search := .done
def c2891 : Cut := ⟨2891,[(58951981266903670,61310060517579817),(339563412097365133,343100530973379353),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f2891 : AnnotatedLeaf := [⟨⟨16531884056536179,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21642707120141583,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33883002861250172,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t2891 : CornerProof.Search := .done
def c2893 : Cut := ⟨2893,[(60720540704910780,61310060517579817),(339563412097365133,340005551956866910),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2893 : AnnotatedLeaf := [⟨⟨35644157473099586,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3381615618418269,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33031820946410080,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2893 : CornerProof.Search := .done
def c2911 : Cut := ⟨2911,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2911 : AnnotatedLeaf := [⟨⟨1619510999249059,[2, 7, 10, 11, 3, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31289288899163828,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39148794139515048,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2911 : CornerProof.Search := .done
def c2915 : Cut := ⟨2915,[(70742377520284405,71331897332953441),(343984810692382908,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7803612254326228),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2915 : AnnotatedLeaf := [⟨⟨13261140863990685,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5332855353093569,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨53463597820843681,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2915 : CornerProof.Search := .done
def c2926 : Cut := ⟨2926,[(70742377520284405,73100456770960552),(344869090411386463,345311230270888240),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-7534522176590841,-7265432098855454),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f2926 : AnnotatedLeaf := [⟨⟨4477582368351973,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25564697912460210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42015313757115752,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2926 : CornerProof.Search := .done
def c2941 : Cut := ⟨2941,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2941 : AnnotatedLeaf := [⟨⟨4477582368351973,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25564697912460210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42015313757115752,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2941 : CornerProof.Search := .done
def c2948 : Cut := ⟨2948,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-642275996969845)]⟩
def f2948 : AnnotatedLeaf := [⟨⟨4477582368351973,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25564697912460210,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨42015313757115752,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2948 : CornerProof.Search := .done
def c2970 : Cut := ⟨2970,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-5439393586742557,-3417015353110497),(-2152720621883098,0)]⟩
def f2970 : AnnotatedLeaf := [⟨⟨2041984456920648,[6, 2, 1, 8, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨9369195494312488,[12, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨60646414086694798,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t2970 : CornerProof.Search := .done
def c3056 : Cut := ⟨3056,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f3056 : AnnotatedLeaf := [⟨⟨57235914109648832,[9, 6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨10352461717212676,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨4469218211066427,[2, 7, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t3056 : CornerProof.Search := .done
def c3107 : Cut := ⟨3107,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(5439393586742556,8159090380113834),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3107 : AnnotatedLeaf := [⟨⟨56780762013401052,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4984102655772000,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨10292729368754883,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3107 : CornerProof.Search := .done
def c3112 : Cut := ⟨3112,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3112 : AnnotatedLeaf := [⟨⟨31901709273195939,[0, 9, 6, 2, 7, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23642138685479073,[0, 9, 2, 7, 11, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16513746079252922,[0, 6, 2, 7, 11, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t3112 : CornerProof.Search := .done
def c3113 : Cut := ⟨3113,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3113 : AnnotatedLeaf := [⟨⟨16785754345431657,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15464211081189437,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39807628611306840,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3113 : CornerProof.Search := .done
def c3123 : Cut := ⟨3123,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3123 : AnnotatedLeaf := [⟨⟨18983144171451662,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨50041284167386694,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3033165699089578,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3123 : CornerProof.Search := .done
def c3127 : Cut := ⟨3127,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3127 : AnnotatedLeaf := [⟨⟨18983144171451662,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨50041284167386694,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3033165699089578,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3127 : CornerProof.Search := .done
def c3138 : Cut := ⟨3138,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3138 : AnnotatedLeaf := [⟨⟨20381133500307052,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22942094691829773,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28734365845791109,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t3138 : CornerProof.Search := .done
def c3143 : Cut := ⟨3143,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3143 : AnnotatedLeaf := [⟨⟨9554541173005718,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47973925903745972,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14529126961176244,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3143 : CornerProof.Search := .done
def c3145 : Cut := ⟨3145,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3145 : AnnotatedLeaf := [⟨⟨9554541173005718,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47973925903745972,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14529126961176244,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t3145 : CornerProof.Search := .done
def cuts : List Cut := [c2887,c2891,c2893,c2911,c2915,c2926,c2941,c2948,c2970,c3056,c3107,c3112,c3113,c3123,c3127,c3138,c3143,c3145]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2887,t2887,c2887.box),(f2891,t2891,c2891.box),(f2893,t2893,c2893.box),(f2911,t2911,c2911.box),(f2915,t2915,c2915.box),(f2926,t2926,c2926.box),(f2941,t2941,c2941.box),(f2948,t2948,c2948.box),(f2970,t2970,c2970.box),(f3056,t3056,c3056.box),(f3107,t3107,c3107.box),(f3112,t3112,c3112.box),(f3113,t3113,c3113.box),(f3123,t3123,c3123.box),(f3127,t3127,c3127.box),(f3138,t3138,c3138.box),(f3143,t3143,c3143.box),(f3145,t3145,c3145.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2887 : FifthStrict.CornerKernel.rawCheck f2887 t2887 c2887.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2887 : StrictCut c2887 := physical c2887 f2887 t2887 check2887
theorem check2891 : FifthStrict.CornerKernel.rawCheck f2891 t2891 c2891.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2891 : StrictCut c2891 := physical c2891 f2891 t2891 check2891
theorem check2893 : FifthStrict.CornerKernel.rawCheck f2893 t2893 c2893.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2893 : StrictCut c2893 := physical c2893 f2893 t2893 check2893
theorem check2911 : FifthStrict.CornerKernel.rawCheck f2911 t2911 c2911.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2911 : StrictCut c2911 := physical c2911 f2911 t2911 check2911
theorem check2915 : FifthStrict.CornerKernel.rawCheck f2915 t2915 c2915.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2915 : StrictCut c2915 := physical c2915 f2915 t2915 check2915
theorem check2926 : FifthStrict.CornerKernel.rawCheck f2926 t2926 c2926.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2926 : StrictCut c2926 := physical c2926 f2926 t2926 check2926
theorem check2941 : FifthStrict.CornerKernel.rawCheck f2941 t2941 c2941.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2941 : StrictCut c2941 := physical c2941 f2941 t2941 check2941
theorem check2948 : FifthStrict.CornerKernel.rawCheck f2948 t2948 c2948.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2948 : StrictCut c2948 := physical c2948 f2948 t2948 check2948
theorem check2970 : FifthStrict.CornerKernel.rawCheck f2970 t2970 c2970.box = true := check_of_batch batchCheckOK 8 rfl
theorem area2970 : StrictCut c2970 := physical c2970 f2970 t2970 check2970
theorem check3056 : FifthStrict.CornerKernel.rawCheck f3056 t3056 c3056.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3056 : StrictCut c3056 := physical c3056 f3056 t3056 check3056
theorem check3107 : FifthStrict.CornerKernel.rawCheck f3107 t3107 c3107.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3107 : StrictCut c3107 := physical c3107 f3107 t3107 check3107
theorem check3112 : FifthStrict.CornerKernel.rawCheck f3112 t3112 c3112.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3112 : StrictCut c3112 := physical c3112 f3112 t3112 check3112
theorem check3113 : FifthStrict.CornerKernel.rawCheck f3113 t3113 c3113.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3113 : StrictCut c3113 := physical c3113 f3113 t3113 check3113
theorem check3123 : FifthStrict.CornerKernel.rawCheck f3123 t3123 c3123.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3123 : StrictCut c3123 := physical c3123 f3123 t3123 check3123
theorem check3127 : FifthStrict.CornerKernel.rawCheck f3127 t3127 c3127.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3127 : StrictCut c3127 := physical c3127 f3127 t3127 check3127
theorem check3138 : FifthStrict.CornerKernel.rawCheck f3138 t3138 c3138.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3138 : StrictCut c3138 := physical c3138 f3138 t3138 check3138
theorem check3143 : FifthStrict.CornerKernel.rawCheck f3143 t3143 c3143.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3143 : StrictCut c3143 := physical c3143 f3143 t3143 check3143
theorem check3145 : FifthStrict.CornerKernel.rawCheck f3145 t3145 c3145.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3145 : StrictCut c3145 := physical c3145 f3145 t3145 check3145
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2887
  · exact area2891
  · exact area2893
  · exact area2911
  · exact area2915
  · exact area2926
  · exact area2941
  · exact area2948
  · exact area2970
  · exact area3056
  · exact area3107
  · exact area3112
  · exact area3113
  · exact area3123
  · exact area3127
  · exact area3138
  · exact area3143
  · exact area3145
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0197
