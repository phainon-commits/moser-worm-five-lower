import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0270
def c12240 : Cut := ⟨12240,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-66112121953858)]⟩
def f12240 : AnnotatedLeaf := [⟨⟨379071439400288,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨65868225300669001,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5810297297858645,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12240 : CornerProof.Search := .done
def c12260 : Cut := ⟨12260,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f12260 : AnnotatedLeaf := [⟨⟨2357601400192783,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1776626240203859,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨67923366397531292,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t12260 : CornerProof.Search := .done
def c12290 : Cut := ⟨12290,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f12290 : AnnotatedLeaf := [⟨⟨16590962780851184,[2, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨11892771188435699,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨43573860068641052,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t12290 : CornerProof.Search := .done
def c12298 : Cut := ⟨12298,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12298 : AnnotatedLeaf := [⟨⟨33427668330451120,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10240693399273228,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨28389232308203586,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩]
def t12298 : CornerProof.Search := .done
def c12309 : Cut := ⟨12309,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12309 : AnnotatedLeaf := [⟨⟨26515292213417285,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5566554631747604,[6, 2, 7, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39975747192763046,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12309 : CornerProof.Search := .done
def c12325 : Cut := ⟨12325,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12325 : AnnotatedLeaf := [⟨⟨30862661393253546,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13796428483521588,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27398504161152800,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t12325 : CornerProof.Search := .done
def c12357 : Cut := ⟨12357,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12357 : AnnotatedLeaf := [⟨⟨30264661977573839,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2318841983005354,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39474090077348742,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12357 : CornerProof.Search := .done
def c12391 : Cut := ⟨12391,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8334031446631147,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12391 : AnnotatedLeaf := [⟨⟨35520155433017161,[0, 6, 2, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9079899674575332,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨27457538930335442,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t12391 : CornerProof.Search := .done
def c12392 : Cut := ⟨12392,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8248284350877893,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12392 : AnnotatedLeaf := [⟨⟨25125033072993207,[12, 9, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨17837656777909602,[9, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨29094904187025126,[9, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩]
def t12392 : CornerProof.Search := .done
def c12402 : Cut := ⟨12402,[(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7938157293193922),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12402 : AnnotatedLeaf := [⟨⟨37109542899193852,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10672079084290617,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24275972054443465,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,.terminal⟩]
def t12402 : CornerProof.Search := .done
def c12403 : Cut := ⟨12403,[(73100456770960552,73689976583629588),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7938157293193922,-7803612254326228),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f12403 : AnnotatedLeaf := [⟨⟨37109542899193852,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10672079084290617,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24275972054443465,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,.terminal⟩]
def t12403 : CornerProof.Search := .done
def c12408 : Cut := ⟨12408,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f12408 : AnnotatedLeaf := [⟨⟨33654014059575991,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21229698427446875,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨17173881550905068,[12, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12408 : CornerProof.Search := .done
def c12412 : Cut := ⟨12412,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12412 : AnnotatedLeaf := [⟨⟨35985014896884117,[0, 6, 2, 7, 10, 1, 11, 12]⟩,.terminal⟩,⟨⟨32899432411187956,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3173146729855862,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩]
def t12412 : CornerProof.Search := .done
def c12413 : Cut := ⟨12413,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f12413 : AnnotatedLeaf := [⟨⟨37109542899193852,[0, 9, 6, 2, 10, 1, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10672079084290617,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24275972054443465,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12413 : CornerProof.Search := .done
def c12439 : Cut := ⟨12439,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f12439 : AnnotatedLeaf := [⟨⟨15229076358433649,[2, 7, 10, 1, 3, 5, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14377076372876444,[2, 7, 10, 1, 5, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42451441306617841,[2, 7, 10, 1, 11, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t12439 : CornerProof.Search := .done
def c12440 : Cut := ⟨12440,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2228157717081403)]⟩
def f12440 : AnnotatedLeaf := [⟨⟨22465456333353408,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨27492169017396535,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22099968687177991,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12440 : CornerProof.Search := .done
def c12441 : Cut := ⟨12441,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2207585273983575)]⟩
def f12441 : AnnotatedLeaf := [⟨⟨22465456333353408,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨27492169017396535,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22099968687177991,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12441 : CornerProof.Search := .done
def c12442 : Cut := ⟨12442,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12442 : AnnotatedLeaf := [⟨⟨23742489765873588,[0, 6, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨26354920255665720,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨21960184016388627,[0, 6, 2, 7, 10, 11, 5]⟩,.terminal⟩]
def t12442 : CornerProof.Search := .done
def cuts : List Cut := [c12240,c12260,c12290,c12298,c12309,c12325,c12357,c12391,c12392,c12402,c12403,c12408,c12412,c12413,c12439,c12440,c12441,c12442]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12240,t12240,c12240.box),(f12260,t12260,c12260.box),(f12290,t12290,c12290.box),(f12298,t12298,c12298.box),(f12309,t12309,c12309.box),(f12325,t12325,c12325.box),(f12357,t12357,c12357.box),(f12391,t12391,c12391.box),(f12392,t12392,c12392.box),(f12402,t12402,c12402.box),(f12403,t12403,c12403.box),(f12408,t12408,c12408.box),(f12412,t12412,c12412.box),(f12413,t12413,c12413.box),(f12439,t12439,c12439.box),(f12440,t12440,c12440.box),(f12441,t12441,c12441.box),(f12442,t12442,c12442.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12240 : FifthStrict.CornerKernel.rawCheck f12240 t12240 c12240.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12240 : StrictCut c12240 := physical c12240 f12240 t12240 check12240
theorem check12260 : FifthStrict.CornerKernel.rawCheck f12260 t12260 c12260.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12260 : StrictCut c12260 := physical c12260 f12260 t12260 check12260
theorem check12290 : FifthStrict.CornerKernel.rawCheck f12290 t12290 c12290.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12290 : StrictCut c12290 := physical c12290 f12290 t12290 check12290
theorem check12298 : FifthStrict.CornerKernel.rawCheck f12298 t12298 c12298.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12298 : StrictCut c12298 := physical c12298 f12298 t12298 check12298
theorem check12309 : FifthStrict.CornerKernel.rawCheck f12309 t12309 c12309.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12309 : StrictCut c12309 := physical c12309 f12309 t12309 check12309
theorem check12325 : FifthStrict.CornerKernel.rawCheck f12325 t12325 c12325.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12325 : StrictCut c12325 := physical c12325 f12325 t12325 check12325
theorem check12357 : FifthStrict.CornerKernel.rawCheck f12357 t12357 c12357.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12357 : StrictCut c12357 := physical c12357 f12357 t12357 check12357
theorem check12391 : FifthStrict.CornerKernel.rawCheck f12391 t12391 c12391.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12391 : StrictCut c12391 := physical c12391 f12391 t12391 check12391
theorem check12392 : FifthStrict.CornerKernel.rawCheck f12392 t12392 c12392.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12392 : StrictCut c12392 := physical c12392 f12392 t12392 check12392
theorem check12402 : FifthStrict.CornerKernel.rawCheck f12402 t12402 c12402.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12402 : StrictCut c12402 := physical c12402 f12402 t12402 check12402
theorem check12403 : FifthStrict.CornerKernel.rawCheck f12403 t12403 c12403.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12403 : StrictCut c12403 := physical c12403 f12403 t12403 check12403
theorem check12408 : FifthStrict.CornerKernel.rawCheck f12408 t12408 c12408.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12408 : StrictCut c12408 := physical c12408 f12408 t12408 check12408
theorem check12412 : FifthStrict.CornerKernel.rawCheck f12412 t12412 c12412.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12412 : StrictCut c12412 := physical c12412 f12412 t12412 check12412
theorem check12413 : FifthStrict.CornerKernel.rawCheck f12413 t12413 c12413.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12413 : StrictCut c12413 := physical c12413 f12413 t12413 check12413
theorem check12439 : FifthStrict.CornerKernel.rawCheck f12439 t12439 c12439.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12439 : StrictCut c12439 := physical c12439 f12439 t12439 check12439
theorem check12440 : FifthStrict.CornerKernel.rawCheck f12440 t12440 c12440.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12440 : StrictCut c12440 := physical c12440 f12440 t12440 check12440
theorem check12441 : FifthStrict.CornerKernel.rawCheck f12441 t12441 c12441.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12441 : StrictCut c12441 := physical c12441 f12441 t12441 check12441
theorem check12442 : FifthStrict.CornerKernel.rawCheck f12442 t12442 c12442.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12442 : StrictCut c12442 := physical c12442 f12442 t12442 check12442
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12240
  · exact area12260
  · exact area12290
  · exact area12298
  · exact area12309
  · exact area12325
  · exact area12357
  · exact area12391
  · exact area12392
  · exact area12402
  · exact area12403
  · exact area12408
  · exact area12412
  · exact area12413
  · exact area12439
  · exact area12440
  · exact area12441
  · exact area12442
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0270
