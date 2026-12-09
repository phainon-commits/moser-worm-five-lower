import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0338
def c28507 : Cut := ⟨28507,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f28507 : AnnotatedLeaf := [⟨⟨747822790182464,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9673325018300699,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨61636446229444771,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28507 : CornerProof.Search := .done
def c28527 : Cut := ⟨28527,[(74279496396298625,74869016208967662),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8610882487532389,-8341792409797002),(-14958332363542032,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28527 : AnnotatedLeaf := [⟨⟨28026191233518539,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7057881584329059,[0, 6, 2, 10, 1, 11, 8, 5, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨36973521220080337,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.rotate 7 .terminal)⟩]
def t28527 : CornerProof.Search := .done
def c28529 : Cut := ⟨28529,[(74279496396298625,74869016208967662),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8341792409797002),(-14958332363542032,-13598483966856393),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28529 : AnnotatedLeaf := [⟨⟨39998817080012635,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18208999986129385,[0, 6, 2, 10, 1, 11, 8, 5, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13849776971785915,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t28529 : CornerProof.Search := .done
def c28532 : Cut := ⟨28532,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28532 : AnnotatedLeaf := [⟨⟨51157397117733183,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14052288570818830,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6847908349375922,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28532 : CornerProof.Search := .done
def c28534 : Cut := ⟨28534,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f28534 : AnnotatedLeaf := [⟨⟨21243816888019509,[6, 2, 7, 10, 1, 11, 3, 12, 4, 0]⟩,.terminal⟩,⟨⟨1725820233864193,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨49087956916044233,[2, 7, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28534 : CornerProof.Search := .done
def c28545 : Cut := ⟨28545,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f28545 : AnnotatedLeaf := [⟨⟨17545012405102578,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21037108747804527,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33475472885020829,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28545 : CornerProof.Search := .done
def c28573 : Cut := ⟨28573,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28573 : AnnotatedLeaf := [⟨⟨2786767425441029,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21144457103946174,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨48126369508540732,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28573 : CornerProof.Search := .done
def c28574 : Cut := ⟨28574,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f28574 : AnnotatedLeaf := [⟨⟨9686312318762125,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16049848007805621,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨46321433711360189,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28574 : CornerProof.Search := .done
def c28577 : Cut := ⟨28577,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-14278408165199213,-13598483966856393),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28577 : AnnotatedLeaf := [⟨⟨9135684862439645,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨19848889233260340,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43073019942227949,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t28577 : CornerProof.Search := .done
def c28578 : Cut := ⟨28578,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8476337448664696),(-14278408165199213,-13598483966856393),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f28578 : AnnotatedLeaf := [⟨⟨9686312318762125,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16049848007805621,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨46321433711360189,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28578 : CornerProof.Search := .done
def c28593 : Cut := ⟨28593,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f28593 : AnnotatedLeaf := [⟨⟨38250294308513258,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5926441169080858,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨27880858560333818,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t28593 : CornerProof.Search := .done
def c28602 : Cut := ⟨28602,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28602 : AnnotatedLeaf := [⟨⟨4094031396560723,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨19437638097341812,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨48525924544025400,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28602 : CornerProof.Search := .done
def c28632 : Cut := ⟨28632,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-679924198342820),(-3229080932824647,-2152720621883098)]⟩
def f28632 : AnnotatedLeaf := [⟨⟨14728417009294912,[2, 10, 1, 11, 8, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨6850960564944181,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨50478216463688842,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28632 : CornerProof.Search := .done
def c28656 : Cut := ⟨28656,[(9432317002704587,11790396253380733),(438602740625763297,442139859501777517),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-13598483966856393),(10763603109415485,15057958292338945),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f28656 : AnnotatedLeaf := [⟨⟨21066485743165553,[8, 2, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35586594624390358,[8, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15404513670372023,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t28656 : CornerProof.Search := .done
def c28670 : Cut := ⟨28670,[(70742377520284405,71921417145622478),(343542670832881130,343984810692382908),(7074237752028440,10611356628042660),(-2039772595028460,-1359848396685640),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f28670 : AnnotatedLeaf := [⟨⟨31015230450319525,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26463504924985384,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨14578858662623025,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28670 : CornerProof.Search := .done
def c28688 : Cut := ⟨28688,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-8907689879102434),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28688 : AnnotatedLeaf := [⟨⟨40543503892109846,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28816174345511843,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2697915800306245,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t28688 : CornerProof.Search := .done
def c28690 : Cut := ⟨28690,[(66026219018932111,70742377520284405),(344426950551884685,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-6799241983428197,-6119317785085377),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3862047088644792,-2152720621883098)]⟩
def f28690 : AnnotatedLeaf := [⟨⟨40543503892109846,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28816174345511843,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2697915800306245,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t28690 : CornerProof.Search := .done
def c28692 : Cut := ⟨28692,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f28692 : AnnotatedLeaf := [⟨⟨30487975162853624,[2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24874762518390520,[4, 0, 6, 2, 10, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨16694856356683791,[4, 0, 6, 2, 10, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t28692 : CornerProof.Search := .done
def cuts : List Cut := [c28507,c28527,c28529,c28532,c28534,c28545,c28573,c28574,c28577,c28578,c28593,c28602,c28632,c28656,c28670,c28688,c28690,c28692]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28507,t28507,c28507.box),(f28527,t28527,c28527.box),(f28529,t28529,c28529.box),(f28532,t28532,c28532.box),(f28534,t28534,c28534.box),(f28545,t28545,c28545.box),(f28573,t28573,c28573.box),(f28574,t28574,c28574.box),(f28577,t28577,c28577.box),(f28578,t28578,c28578.box),(f28593,t28593,c28593.box),(f28602,t28602,c28602.box),(f28632,t28632,c28632.box),(f28656,t28656,c28656.box),(f28670,t28670,c28670.box),(f28688,t28688,c28688.box),(f28690,t28690,c28690.box),(f28692,t28692,c28692.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28507 : FifthStrict.CornerKernel.rawCheck f28507 t28507 c28507.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28507 : StrictCut c28507 := physical c28507 f28507 t28507 check28507
theorem check28527 : FifthStrict.CornerKernel.rawCheck f28527 t28527 c28527.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28527 : StrictCut c28527 := physical c28527 f28527 t28527 check28527
theorem check28529 : FifthStrict.CornerKernel.rawCheck f28529 t28529 c28529.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28529 : StrictCut c28529 := physical c28529 f28529 t28529 check28529
theorem check28532 : FifthStrict.CornerKernel.rawCheck f28532 t28532 c28532.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28532 : StrictCut c28532 := physical c28532 f28532 t28532 check28532
theorem check28534 : FifthStrict.CornerKernel.rawCheck f28534 t28534 c28534.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28534 : StrictCut c28534 := physical c28534 f28534 t28534 check28534
theorem check28545 : FifthStrict.CornerKernel.rawCheck f28545 t28545 c28545.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28545 : StrictCut c28545 := physical c28545 f28545 t28545 check28545
theorem check28573 : FifthStrict.CornerKernel.rawCheck f28573 t28573 c28573.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28573 : StrictCut c28573 := physical c28573 f28573 t28573 check28573
theorem check28574 : FifthStrict.CornerKernel.rawCheck f28574 t28574 c28574.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28574 : StrictCut c28574 := physical c28574 f28574 t28574 check28574
theorem check28577 : FifthStrict.CornerKernel.rawCheck f28577 t28577 c28577.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28577 : StrictCut c28577 := physical c28577 f28577 t28577 check28577
theorem check28578 : FifthStrict.CornerKernel.rawCheck f28578 t28578 c28578.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28578 : StrictCut c28578 := physical c28578 f28578 t28578 check28578
theorem check28593 : FifthStrict.CornerKernel.rawCheck f28593 t28593 c28593.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28593 : StrictCut c28593 := physical c28593 f28593 t28593 check28593
theorem check28602 : FifthStrict.CornerKernel.rawCheck f28602 t28602 c28602.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28602 : StrictCut c28602 := physical c28602 f28602 t28602 check28602
theorem check28632 : FifthStrict.CornerKernel.rawCheck f28632 t28632 c28632.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28632 : StrictCut c28632 := physical c28632 f28632 t28632 check28632
theorem check28656 : FifthStrict.CornerKernel.rawCheck f28656 t28656 c28656.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28656 : StrictCut c28656 := physical c28656 f28656 t28656 check28656
theorem check28670 : FifthStrict.CornerKernel.rawCheck f28670 t28670 c28670.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28670 : StrictCut c28670 := physical c28670 f28670 t28670 check28670
theorem check28688 : FifthStrict.CornerKernel.rawCheck f28688 t28688 c28688.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28688 : StrictCut c28688 := physical c28688 f28688 t28688 check28688
theorem check28690 : FifthStrict.CornerKernel.rawCheck f28690 t28690 c28690.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28690 : StrictCut c28690 := physical c28690 f28690 t28690 check28690
theorem check28692 : FifthStrict.CornerKernel.rawCheck f28692 t28692 c28692.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28692 : StrictCut c28692 := physical c28692 f28692 t28692 check28692
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28507
  · exact area28527
  · exact area28529
  · exact area28532
  · exact area28534
  · exact area28545
  · exact area28573
  · exact area28574
  · exact area28577
  · exact area28578
  · exact area28593
  · exact area28602
  · exact area28632
  · exact area28656
  · exact area28670
  · exact area28688
  · exact area28690
  · exact area28692
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0338
