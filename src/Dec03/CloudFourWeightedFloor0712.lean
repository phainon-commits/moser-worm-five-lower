import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0712
def c6303 : Cut := ⟨6303,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6303 : AnnotatedLeaf := [⟨⟨15201631335017783,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17445039249243780,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2017305523596192,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨94849699262500,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20342499244802865,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16956268986004813,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t6303 : CornerProof.Search := .done
theorem check6303 : FifthStrict.CornerKernel.rawCheck f6303 t6303 c6303.box = true := by decide +kernel
theorem area6303 : StrictCut c6303 := physical c6303 f6303 t6303 check6303
def c6398 : Cut := ⟨6398,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8917674179332329),(-5439393586742557,-2719696793371279),(-2152720621883098,-85325558828131)]⟩
def f6398 : AnnotatedLeaf := [⟨⟨579902942990712,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨3113664624015768,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20386952418869039,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6073242586131612,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26154559765833059,[2, 7, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨15749271700087743,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6398 : CornerProof.Search := .done
theorem check6398 : FifthStrict.CornerKernel.rawCheck f6398 t6398 c6398.box = true := by decide +kernel
theorem area6398 : StrictCut c6398 := physical c6398 f6398 t6398 check6398
def c6481 : Cut := ⟨6481,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6481 : AnnotatedLeaf := [⟨⟨7105412135345351,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨269382631297798,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2559784056106733,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨32488320025707225,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15868650380702128,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13766044808768699,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6481 : CornerProof.Search := .done
theorem check6481 : FifthStrict.CornerKernel.rawCheck f6481 t6481 c6481.box = true := by decide +kernel
theorem area6481 : StrictCut c6481 := physical c6481 f6481 t6481 check6481
def c6485 : Cut := ⟨6485,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6485 : AnnotatedLeaf := [⟨⟨14073261668212771,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15340706614134551,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22356485529743780,[2, 7, 1, 8, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨5343775110353040,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9781000690852575,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨5162364424631217,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩]
def t6485 : CornerProof.Search := .done
theorem check6485 : FifthStrict.CornerKernel.rawCheck f6485 t6485 c6485.box = true := by decide +kernel
theorem area6485 : StrictCut c6485 := physical c6485 f6485 t6485 check6485
def c6510 : Cut := ⟨6510,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6510 : AnnotatedLeaf := [⟨⟨15444340638617067,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4138963345807600,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6877428623148433,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨2805779103857775,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6113729958968645,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36677352367528413,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6510 : CornerProof.Search := .done
theorem check6510 : FifthStrict.CornerKernel.rawCheck f6510 t6510 c6510.box = true := by decide +kernel
theorem area6510 : StrictCut c6510 := physical c6510 f6510 t6510 check6510
def c6565 : Cut := ⟨6565,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,13290641315047407),(-10878787173485114,-5439393586742557),(2857934603789430,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6565 : AnnotatedLeaf := [⟨⟨3153141311118659,[4, 0, 9, 8, 5, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10160837454338977,[4, 0, 9, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12522282915719949,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13082970117133969,[9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6845860407341631,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26292501832274747,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6565 : CornerProof.Search := .done
theorem check6565 : FifthStrict.CornerKernel.rawCheck f6565 t6565 c6565.box = true := by decide +kernel
theorem area6565 : StrictCut c6565 := physical c6565 f6565 t6565 check6565
def c6640 : Cut := ⟨6640,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6640 : AnnotatedLeaf := [⟨⟨9137336791920301,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4570763290364913,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9520766347049027,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17662313593459935,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9772768326898292,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21393645688235466,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6640 : CornerProof.Search := .done
theorem check6640 : FifthStrict.CornerKernel.rawCheck f6640 t6640 c6640.box = true := by decide +kernel
theorem area6640 : StrictCut c6640 := physical c6640 f6640 t6640 check6640
def c6751 : Cut := ⟨6751,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8340652098371352,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6751 : AnnotatedLeaf := [⟨⟨1445450764761267,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16701474342293016,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8563557221496098,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10096025601508696,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21533717631258614,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13717368476610243,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t6751 : CornerProof.Search := .done
theorem check6751 : FifthStrict.CornerKernel.rawCheck f6751 t6751 c6751.box = true := by decide +kernel
theorem area6751 : StrictCut c6751 := physical c6751 f6751 t6751 check6751
def c6784 : Cut := ⟨6784,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6784 : AnnotatedLeaf := [⟨⟨7722140399962697,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8304052236615584,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9119678772013915,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7432725829599980,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13163382690896648,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26315614108839109,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t6784 : CornerProof.Search := .done
theorem check6784 : FifthStrict.CornerKernel.rawCheck f6784 t6784 c6784.box = true := by decide +kernel
theorem area6784 : StrictCut c6784 := physical c6784 f6784 t6784 check6784
def c6841 : Cut := ⟨6841,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6841 : AnnotatedLeaf := [⟨⟨11273529493537517,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1635601605748518,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11844022292358024,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10162713978204789,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2078947050379696,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35062779617699388,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6841 : CornerProof.Search := .done
theorem check6841 : FifthStrict.CornerKernel.rawCheck f6841 t6841 c6841.box = true := by decide +kernel
theorem area6841 : StrictCut c6841 := physical c6841 f6841 t6841 check6841
def c6843 : Cut := ⟨6843,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6843 : AnnotatedLeaf := [⟨⟨11273529493537517,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1635601605748518,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11844022292358024,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10162713978204789,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2078947050379696,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨35062779617699388,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6843 : CornerProof.Search := .done
theorem check6843 : FifthStrict.CornerKernel.rawCheck f6843 t6843 c6843.box = true := by decide +kernel
theorem area6843 : StrictCut c6843 := physical c6843 f6843 t6843 check6843
def c6852 : Cut := ⟨6852,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6852 : AnnotatedLeaf := [⟨⟨11273529493537517,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1635601605748518,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11844022292358024,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10162713978204789,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2078947050379696,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35062779617699388,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6852 : CornerProof.Search := .done
theorem check6852 : FifthStrict.CornerKernel.rawCheck f6852 t6852 c6852.box = true := by decide +kernel
theorem area6852 : StrictCut c6852 := physical c6852 f6852 t6852 check6852
def c6889 : Cut := ⟨6889,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6889 : AnnotatedLeaf := [⟨⟨1393518065498116,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2054044954661603,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨528182669229352,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19590016869891954,[5, 1, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨25291831033282750,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23200000445364158,[5, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t6889 : CornerProof.Search := .done
theorem check6889 : FifthStrict.CornerKernel.rawCheck f6889 t6889 c6889.box = true := by decide +kernel
theorem area6889 : StrictCut c6889 := physical c6889 f6889 t6889 check6889
def c6891 : Cut := ⟨6891,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f6891 : AnnotatedLeaf := [⟨⟨1393518065498116,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2054044954661603,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨528182669229352,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19590016869891954,[5, 1, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨25291831033282750,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23200000445364158,[5, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t6891 : CornerProof.Search := .done
theorem check6891 : FifthStrict.CornerKernel.rawCheck f6891 t6891 c6891.box = true := by decide +kernel
theorem area6891 : StrictCut c6891 := physical c6891 f6891 t6891 check6891
def c6893 : Cut := ⟨6893,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6893 : AnnotatedLeaf := [⟨⟨1393518065498116,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2054044954661603,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨528182669229352,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19590016869891954,[5, 1, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨25291831033282750,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23200000445364158,[5, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t6893 : CornerProof.Search := .done
theorem check6893 : FifthStrict.CornerKernel.rawCheck f6893 t6893 c6893.box = true := by decide +kernel
theorem area6893 : StrictCut c6893 := physical c6893 f6893 t6893 check6893
def c6921 : Cut := ⟨6921,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6921 : AnnotatedLeaf := [⟨⟨10287541139633829,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5056936881574366,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21824943081306512,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10860566978487058,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1601596544622507,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨22426009412303661,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6921 : CornerProof.Search := .done
theorem check6921 : FifthStrict.CornerKernel.rawCheck f6921 t6921 c6921.box = true := by decide +kernel
theorem area6921 : StrictCut c6921 := physical c6921 f6921 t6921 check6921
def c6942 : Cut := ⟨6942,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6942 : AnnotatedLeaf := [⟨⟨37687986570057998,[7, 1, 3, 4, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨291616074556793,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2713375903935647,[0, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1064045453011729,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2457765712118919,[0, 9, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27842804324246847,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def t6942 : CornerProof.Search := .done
theorem check6942 : FifthStrict.CornerKernel.rawCheck f6942 t6942 c6942.box = true := by decide +kernel
theorem area6942 : StrictCut c6942 := physical c6942 f6942 t6942 check6942
def c7023 : Cut := ⟨7023,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7023 : AnnotatedLeaf := [⟨⟨3245121241487864,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21049598757772389,[4, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6479453731765994,[5, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨13792450255812348,[4, 9, 6, 2, 1, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨7033065597460743,[4, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20457904453628595,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t7023 : CornerProof.Search := .done
theorem check7023 : FifthStrict.CornerKernel.rawCheck f7023 t7023 c7023.box = true := by decide +kernel
theorem area7023 : StrictCut c7023 := physical c7023 f7023 t7023 check7023
def cuts : List Cut := [c6303,c6398,c6481,c6485,c6510,c6565,c6640,c6751,c6784,c6841,c6843,c6852,c6889,c6891,c6893,c6921,c6942,c7023]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6303
  · exact area6398
  · exact area6481
  · exact area6485
  · exact area6510
  · exact area6565
  · exact area6640
  · exact area6751
  · exact area6784
  · exact area6841
  · exact area6843
  · exact area6852
  · exact area6889
  · exact area6891
  · exact area6893
  · exact area6921
  · exact area6942
  · exact area7023
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0712
