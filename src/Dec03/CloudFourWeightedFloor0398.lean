import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0398
def c34936 : Cut := ⟨34936,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12918559768513574,-12578597669342164),(-9687242798473938,-9149062643003164),(-13768465016442098,-13598483966856393),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f34936 : AnnotatedLeaf := [⟨⟨24639002248431812,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22683156376172826,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24735435413323297,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34936 : CornerProof.Search := .done
def c34937 : Cut := ⟨34937,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9546234733852997,-9149062643003164),(-11558711371827934,-10878787173485114),(-9687242798473938,-9418152720738551),(-2719696793371279,-1359848396685640),(-2152720621883098,-1384848959081083)]⟩
def f34937 : AnnotatedLeaf := [⟨⟨26517403762635568,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4117130967421924,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41423059307870442,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.rotate 9 .terminal)⟩]
def t34937 : CornerProof.Search := .done
def c34940 : Cut := ⟨34940,[(73100456770960552,74279496396298625),(345532300200639129,345753370130390018),(7074237752028440,10611356628042660),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f34940 : AnnotatedLeaf := [⟨⟨31967993180453984,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨26127533654594972,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13962067202878979,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩]
def t34940 : CornerProof.Search := .done
def c34945 : Cut := ⟨34945,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-15298294462713442,-14958332363542032),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f34945 : AnnotatedLeaf := [⟨⟨27178717906870797,[6, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨20520409156252133,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24358466974805005,[6, 2, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩]
def t34945 : CornerProof.Search := .done
def c34951 : Cut := ⟨34951,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f34951 : AnnotatedLeaf := [⟨⟨24807841045540428,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29413430703281831,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17836322289105676,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34951 : CornerProof.Search := .done
def c34968 : Cut := ⟨34968,[(9432317002704587,11790396253380733),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-5439393586742557,-4759469388399738),(1076360310941548,2152720621883097)]⟩
def f34968 : AnnotatedLeaf := [⟨⟨18622577213241052,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30028652244224572,[8, 0, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23406364580462310,[2, 6, 10, 1, 4]⟩,.terminal⟩]
def t34968 : CornerProof.Search := .done
def c34984 : Cut := ⟨34984,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34984 : AnnotatedLeaf := [⟨⟨28634140577955785,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨14739464086979273,[0, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨28683989372992877,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t34984 : CornerProof.Search := .done
def c34987 : Cut := ⟨34987,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(14148475504056880,15917034942063990),(-13598483966856393,-10878787173485114),(-15912631253494987,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
def f34987 : AnnotatedLeaf := [⟨⟨26945099260664490,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19750625373134729,[0, 9, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25361869404128716,[0, 2, 7, 1, 11, 4]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩]
def t34987 : CornerProof.Search := .done
def c34988 : Cut := ⟨34988,[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f34988 : AnnotatedLeaf := [⟨⟨43654861955654125,[4, 9, 2, 7, 1, 11, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27834007289151110,[4, 9, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨568724793122699,[4, 9, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t34988 : CornerProof.Search := .done
def c34992 : Cut := ⟨34992,[(61310060517579817,63668139768255964),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10369267926042925,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f34992 : AnnotatedLeaf := [⟨⟨41940837694049129,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨119092540027839,[2, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29997663803850967,[2, 7, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t34992 : CornerProof.Search := .done
def c34995 : Cut := ⟨34995,[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2421810699618486,-2152720621883098)]⟩
def f34995 : AnnotatedLeaf := [⟨⟨10320489752417558,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨32701138238375349,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29035966047135028,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t34995 : CornerProof.Search := .done
def c35001 : Cut := ⟨35001,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,339962099171409),(-269090077735388,0)]⟩
def f35001 : AnnotatedLeaf := [⟨⟨18554197799090790,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44065427895910947,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9437968342926197,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩]
def t35001 : CornerProof.Search := .done
def c35003 : Cut := ⟨35003,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-679924198342820,0),(-4305441243766195,-2152720621883098)]⟩
def f35003 : AnnotatedLeaf := [⟨⟨27156531301608925,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19254917909144948,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25646144827174062,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t35003 : CornerProof.Search := .done
def c35014 : Cut := ⟨35014,[(66026219018932111,67205258644270184),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(679924198342819,1019886297514229),(-5381801554707744,-4843621399236970),(-3059658892542689,-2719696793371279),(-6458161865649292,-6189071787913905),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def f35014 : AnnotatedLeaf := [⟨⟨29546024458531774,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3126219149681067,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39385350429715093,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t35014 : CornerProof.Search := .done
def c35016 : Cut := ⟨35016,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(3399620991714097,3569602041299802),(-7534522176590841,-6458161865649292),(-1444838921478493,-1359848396685640),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35016 : AnnotatedLeaf := [⟨⟨42636289788097058,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2777328171629765,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨26643976078201112,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35016 : CornerProof.Search := .done
def c35017 : Cut := ⟨35017,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,3399620991714097),(-7534522176590841,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(-169981049585705,0),(-1076360310941549,0)]⟩
def f35017 : AnnotatedLeaf := [⟨⟨18106661124945740,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨10438936090262555,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨43511996822719639,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩]
def t35017 : CornerProof.Search := .done
def c35018 : Cut := ⟨35018,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-6189071787913905),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35018 : AnnotatedLeaf := [⟨⟨26765908570772883,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨26367703102365157,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18923982364789894,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t35018 : CornerProof.Search := .done
def c35019 : Cut := ⟨35019,[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-7803612254326228,-7534522176590841),(-5779355685913967,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f35019 : AnnotatedLeaf := [⟨⟨20214456286904387,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6168374901351172,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨45674762849672376,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t35019 : CornerProof.Search := .done
def cuts : List Cut := [c34936,c34937,c34940,c34945,c34951,c34968,c34984,c34987,c34988,c34992,c34995,c35001,c35003,c35014,c35016,c35017,c35018,c35019]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34936,t34936,c34936.box),(f34937,t34937,c34937.box),(f34940,t34940,c34940.box),(f34945,t34945,c34945.box),(f34951,t34951,c34951.box),(f34968,t34968,c34968.box),(f34984,t34984,c34984.box),(f34987,t34987,c34987.box),(f34988,t34988,c34988.box),(f34992,t34992,c34992.box),(f34995,t34995,c34995.box),(f35001,t35001,c35001.box),(f35003,t35003,c35003.box),(f35014,t35014,c35014.box),(f35016,t35016,c35016.box),(f35017,t35017,c35017.box),(f35018,t35018,c35018.box),(f35019,t35019,c35019.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34936 : FifthStrict.CornerKernel.rawCheck f34936 t34936 c34936.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34936 : StrictCut c34936 := physical c34936 f34936 t34936 check34936
theorem check34937 : FifthStrict.CornerKernel.rawCheck f34937 t34937 c34937.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34937 : StrictCut c34937 := physical c34937 f34937 t34937 check34937
theorem check34940 : FifthStrict.CornerKernel.rawCheck f34940 t34940 c34940.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34940 : StrictCut c34940 := physical c34940 f34940 t34940 check34940
theorem check34945 : FifthStrict.CornerKernel.rawCheck f34945 t34945 c34945.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34945 : StrictCut c34945 := physical c34945 f34945 t34945 check34945
theorem check34951 : FifthStrict.CornerKernel.rawCheck f34951 t34951 c34951.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34951 : StrictCut c34951 := physical c34951 f34951 t34951 check34951
theorem check34968 : FifthStrict.CornerKernel.rawCheck f34968 t34968 c34968.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34968 : StrictCut c34968 := physical c34968 f34968 t34968 check34968
theorem check34984 : FifthStrict.CornerKernel.rawCheck f34984 t34984 c34984.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34984 : StrictCut c34984 := physical c34984 f34984 t34984 check34984
theorem check34987 : FifthStrict.CornerKernel.rawCheck f34987 t34987 c34987.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34987 : StrictCut c34987 := physical c34987 f34987 t34987 check34987
theorem check34988 : FifthStrict.CornerKernel.rawCheck f34988 t34988 c34988.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34988 : StrictCut c34988 := physical c34988 f34988 t34988 check34988
theorem check34992 : FifthStrict.CornerKernel.rawCheck f34992 t34992 c34992.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34992 : StrictCut c34992 := physical c34992 f34992 t34992 check34992
theorem check34995 : FifthStrict.CornerKernel.rawCheck f34995 t34995 c34995.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34995 : StrictCut c34995 := physical c34995 f34995 t34995 check34995
theorem check35001 : FifthStrict.CornerKernel.rawCheck f35001 t35001 c35001.box = true := check_of_batch batchCheckOK 11 rfl
theorem area35001 : StrictCut c35001 := physical c35001 f35001 t35001 check35001
theorem check35003 : FifthStrict.CornerKernel.rawCheck f35003 t35003 c35003.box = true := check_of_batch batchCheckOK 12 rfl
theorem area35003 : StrictCut c35003 := physical c35003 f35003 t35003 check35003
theorem check35014 : FifthStrict.CornerKernel.rawCheck f35014 t35014 c35014.box = true := check_of_batch batchCheckOK 13 rfl
theorem area35014 : StrictCut c35014 := physical c35014 f35014 t35014 check35014
theorem check35016 : FifthStrict.CornerKernel.rawCheck f35016 t35016 c35016.box = true := check_of_batch batchCheckOK 14 rfl
theorem area35016 : StrictCut c35016 := physical c35016 f35016 t35016 check35016
theorem check35017 : FifthStrict.CornerKernel.rawCheck f35017 t35017 c35017.box = true := check_of_batch batchCheckOK 15 rfl
theorem area35017 : StrictCut c35017 := physical c35017 f35017 t35017 check35017
theorem check35018 : FifthStrict.CornerKernel.rawCheck f35018 t35018 c35018.box = true := check_of_batch batchCheckOK 16 rfl
theorem area35018 : StrictCut c35018 := physical c35018 f35018 t35018 check35018
theorem check35019 : FifthStrict.CornerKernel.rawCheck f35019 t35019 c35019.box = true := check_of_batch batchCheckOK 17 rfl
theorem area35019 : StrictCut c35019 := physical c35019 f35019 t35019 check35019
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34936
  · exact area34937
  · exact area34940
  · exact area34945
  · exact area34951
  · exact area34968
  · exact area34984
  · exact area34987
  · exact area34988
  · exact area34992
  · exact area34995
  · exact area35001
  · exact area35003
  · exact area35014
  · exact area35016
  · exact area35017
  · exact area35018
  · exact area35019
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0398
