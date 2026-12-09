import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0308
def c19496 : Cut := ⟨19496,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12736464373700213,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19496 : AnnotatedLeaf := [⟨⟨24554547937973193,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17685880011927726,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29817166088027015,[2, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19496 : CornerProof.Search := .done
def c19508 : Cut := ⟨19508,[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-11273886167354476,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19508 : AnnotatedLeaf := [⟨⟨24554547937973193,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17685880011927726,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29817166088027015,[2, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19508 : CornerProof.Search := .done
def c19519 : Cut := ⟨19519,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6458161865649292,-5381801554707744),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]⟩
def f19519 : AnnotatedLeaf := [⟨⟨2494870830962261,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19104805223402127,[0, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨50457917983563546,[0, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19519 : CornerProof.Search := .done
def c19521 : Cut := ⟨19521,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6458161865649292,-5381801554707744),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f19521 : AnnotatedLeaf := [⟨⟨590409444594094,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32783942718078071,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38683241875255770,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19521 : CornerProof.Search := .done
def c19525 : Cut := ⟨19525,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19525 : AnnotatedLeaf := [⟨⟨5201613104875788,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨34734296502684321,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨32121684430367826,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t19525 : CornerProof.Search := .done
def c19533 : Cut := ⟨19533,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-7803612254326228,-7534522176590841),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19533 : AnnotatedLeaf := [⟨⟨38649735243418705,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13730942483733268,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19676916310775962,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t19533 : CornerProof.Search := .done
def c19536 : Cut := ⟨19536,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12736463653124273,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19536 : AnnotatedLeaf := [⟨⟨20536246334557759,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28991674218670919,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22529673484699257,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t19536 : CornerProof.Search := .done
def c19537 : Cut := ⟨19537,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19537 : AnnotatedLeaf := [⟨⟨46260787806432454,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8652243042107000,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17144563189388481,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19537 : CornerProof.Search := .done
def c19541 : Cut := ⟨19541,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19541 : AnnotatedLeaf := [⟨⟨46260787806432454,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8652243042107000,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17144563189388481,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19541 : CornerProof.Search := .done
def c19542 : Cut := ⟨19542,[(56593902016227524,61310060517579817),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-15217199089979302,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19542 : AnnotatedLeaf := [⟨⟨7312013442290895,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11391066442951736,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53354514152685304,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19542 : CornerProof.Search := .done
def c19545 : Cut := ⟨19545,[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-11273884726202596,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19545 : AnnotatedLeaf := [⟨⟨20536246334557759,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28991674218670919,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22529673484699257,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t19545 : CornerProof.Search := .done
def c19555 : Cut := ⟨19555,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-13705577043979471,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f19555 : AnnotatedLeaf := [⟨⟨12840933630492522,[0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨22313134312032925,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36903526095402488,[0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t19555 : CornerProof.Search := .done
def c19582 : Cut := ⟨19582,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19582 : AnnotatedLeaf := [⟨⟨28129361062876629,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26139508978205729,[6, 2, 7, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17788723996845576,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t19582 : CornerProof.Search := .done
def c19585 : Cut := ⟨19585,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-9149062643003164,-8610882487532389),(-16488161809813376,-16318180760227671),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f19585 : AnnotatedLeaf := [⟨⟨22347926938713034,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨29794131653113693,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨19915535446101208,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩]
def t19585 : CornerProof.Search := .done
def c19587 : Cut := ⟨19587,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f19587 : AnnotatedLeaf := [⟨⟨28129361062876629,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨26139508978205729,[6, 2, 7, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17788723996845576,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t19587 : CornerProof.Search := .done
def c19590 : Cut := ⟨19590,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4251025510476573,-1076360310941549)]⟩
def f19590 : AnnotatedLeaf := [⟨⟨23911749163158603,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23474561833014844,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24671283041754488,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19590 : CornerProof.Search := .done
def c19610 : Cut := ⟨19610,[(72510936958291515,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-17806152062712)]⟩
def f19610 : AnnotatedLeaf := [⟨⟨12702612292481946,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15523558220042233,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.rotate 5 .terminal)⟩,⟨⟨43831423525403756,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19610 : CornerProof.Search := .done
def c19626 : Cut := ⟨19626,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f19626 : AnnotatedLeaf := [⟨⟨14616392800222643,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14143474487568998,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨43297726750136294,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t19626 : CornerProof.Search := .done
def cuts : List Cut := [c19496,c19508,c19519,c19521,c19525,c19533,c19536,c19537,c19541,c19542,c19545,c19555,c19582,c19585,c19587,c19590,c19610,c19626]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19496,t19496,c19496.box),(f19508,t19508,c19508.box),(f19519,t19519,c19519.box),(f19521,t19521,c19521.box),(f19525,t19525,c19525.box),(f19533,t19533,c19533.box),(f19536,t19536,c19536.box),(f19537,t19537,c19537.box),(f19541,t19541,c19541.box),(f19542,t19542,c19542.box),(f19545,t19545,c19545.box),(f19555,t19555,c19555.box),(f19582,t19582,c19582.box),(f19585,t19585,c19585.box),(f19587,t19587,c19587.box),(f19590,t19590,c19590.box),(f19610,t19610,c19610.box),(f19626,t19626,c19626.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19496 : FifthStrict.CornerKernel.rawCheck f19496 t19496 c19496.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19496 : StrictCut c19496 := physical c19496 f19496 t19496 check19496
theorem check19508 : FifthStrict.CornerKernel.rawCheck f19508 t19508 c19508.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19508 : StrictCut c19508 := physical c19508 f19508 t19508 check19508
theorem check19519 : FifthStrict.CornerKernel.rawCheck f19519 t19519 c19519.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19519 : StrictCut c19519 := physical c19519 f19519 t19519 check19519
theorem check19521 : FifthStrict.CornerKernel.rawCheck f19521 t19521 c19521.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19521 : StrictCut c19521 := physical c19521 f19521 t19521 check19521
theorem check19525 : FifthStrict.CornerKernel.rawCheck f19525 t19525 c19525.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19525 : StrictCut c19525 := physical c19525 f19525 t19525 check19525
theorem check19533 : FifthStrict.CornerKernel.rawCheck f19533 t19533 c19533.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19533 : StrictCut c19533 := physical c19533 f19533 t19533 check19533
theorem check19536 : FifthStrict.CornerKernel.rawCheck f19536 t19536 c19536.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19536 : StrictCut c19536 := physical c19536 f19536 t19536 check19536
theorem check19537 : FifthStrict.CornerKernel.rawCheck f19537 t19537 c19537.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19537 : StrictCut c19537 := physical c19537 f19537 t19537 check19537
theorem check19541 : FifthStrict.CornerKernel.rawCheck f19541 t19541 c19541.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19541 : StrictCut c19541 := physical c19541 f19541 t19541 check19541
theorem check19542 : FifthStrict.CornerKernel.rawCheck f19542 t19542 c19542.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19542 : StrictCut c19542 := physical c19542 f19542 t19542 check19542
theorem check19545 : FifthStrict.CornerKernel.rawCheck f19545 t19545 c19545.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19545 : StrictCut c19545 := physical c19545 f19545 t19545 check19545
theorem check19555 : FifthStrict.CornerKernel.rawCheck f19555 t19555 c19555.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19555 : StrictCut c19555 := physical c19555 f19555 t19555 check19555
theorem check19582 : FifthStrict.CornerKernel.rawCheck f19582 t19582 c19582.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19582 : StrictCut c19582 := physical c19582 f19582 t19582 check19582
theorem check19585 : FifthStrict.CornerKernel.rawCheck f19585 t19585 c19585.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19585 : StrictCut c19585 := physical c19585 f19585 t19585 check19585
theorem check19587 : FifthStrict.CornerKernel.rawCheck f19587 t19587 c19587.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19587 : StrictCut c19587 := physical c19587 f19587 t19587 check19587
theorem check19590 : FifthStrict.CornerKernel.rawCheck f19590 t19590 c19590.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19590 : StrictCut c19590 := physical c19590 f19590 t19590 check19590
theorem check19610 : FifthStrict.CornerKernel.rawCheck f19610 t19610 c19610.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19610 : StrictCut c19610 := physical c19610 f19610 t19610 check19610
theorem check19626 : FifthStrict.CornerKernel.rawCheck f19626 t19626 c19626.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19626 : StrictCut c19626 := physical c19626 f19626 t19626 check19626
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19496
  · exact area19508
  · exact area19519
  · exact area19521
  · exact area19525
  · exact area19533
  · exact area19536
  · exact area19537
  · exact area19541
  · exact area19542
  · exact area19545
  · exact area19555
  · exact area19582
  · exact area19585
  · exact area19587
  · exact area19590
  · exact area19610
  · exact area19626
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0308
