import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0293
def c17522 : Cut := ⟨17522,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(0,3537118876014220),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17522 : AnnotatedLeaf := [⟨⟨48701969388768184,[2, 7, 10, 11, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨13028834530686997,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10326790118472754,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17522 : CornerProof.Search := .done
def c17581 : Cut := ⟨17581,[(63668139768255964,64847179393594037),(311266461089251372,325414936593308252),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(6799241983428195,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def f17581 : AnnotatedLeaf := [⟨⟨27996681703204969,[0, 9, 2, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨34188691639515769,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9872220695207197,[0, 2, 10, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t17581 : CornerProof.Search := .done
def c17592 : Cut := ⟨17592,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17592 : AnnotatedLeaf := [⟨⟨6311519329520149,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17842226904533926,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47903847803873860,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t17592 : CornerProof.Search := .done
def c17594 : Cut := ⟨17594,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]⟩
def f17594 : AnnotatedLeaf := [⟨⟨6311519329520149,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17842226904533926,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47903847803873860,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t17594 : CornerProof.Search := .done
def c17595 : Cut := ⟨17595,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17595 : AnnotatedLeaf := [⟨⟨6311519329520149,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17842226904533926,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47903847803873860,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17595 : CornerProof.Search := .done
def c17596 : Cut := ⟨17596,[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12471122371718709,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17596 : AnnotatedLeaf := [⟨⟨30870942324017979,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10614837972738768,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30571813741171188,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17596 : CornerProof.Search := .done
def c17597 : Cut := ⟨17597,[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12373913074481842,-10763603109415486),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17597 : AnnotatedLeaf := [⟨⟨30870942324017979,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10614837972738768,[2, 7, 1, 11, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30571813741171188,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17597 : CornerProof.Search := .done
def c17599 : Cut := ⟨17599,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f17599 : AnnotatedLeaf := [⟨⟨28896500577362124,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨5883797995216169,[6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨37277295465349641,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17599 : CornerProof.Search := .done
def c17602 : Cut := ⟨17602,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8620982800488684),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17602 : AnnotatedLeaf := [⟨⟨457672727667988,[4, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42505702289801622,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29094219020458324,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t17602 : CornerProof.Search := .done
def c17605 : Cut := ⟨17605,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8736273509797488),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]⟩
def f17605 : AnnotatedLeaf := [⟨⟨28896500577362124,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨5883797995216169,[6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨37277295465349641,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17605 : CornerProof.Search := .done
def c17606 : Cut := ⟨17606,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f17606 : AnnotatedLeaf := [⟨⟨28896500577362124,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨5883797995216169,[6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨37277295465349641,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t17606 : CornerProof.Search := .done
def c17615 : Cut := ⟨17615,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(6189958033024885,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17615 : AnnotatedLeaf := [⟨⟨5905580207376502,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22319617887916135,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨43832395942635297,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t17615 : CornerProof.Search := .done
def c17619 : Cut := ⟨17619,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-320219624448909)]⟩
def f17619 : AnnotatedLeaf := [⟨⟨20715697125597934,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16918719341406084,[2, 7, 10, 1, 8, 12, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34423177570923916,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t17619 : CornerProof.Search := .done
def c17620 : Cut := ⟨17620,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-350480211065137)]⟩
def f17620 : AnnotatedLeaf := [⟨⟨20715697125597934,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16918719341406084,[2, 7, 10, 1, 8, 12, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34423177570923916,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t17620 : CornerProof.Search := .done
def c17621 : Cut := ⟨17621,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-415878242262079)]⟩
def f17621 : AnnotatedLeaf := [⟨⟨20715697125597934,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16918719341406084,[2, 7, 10, 1, 8, 12, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34423177570923916,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t17621 : CornerProof.Search := .done
def c17625 : Cut := ⟨17625,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8969564293950922),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f17625 : AnnotatedLeaf := [⟨⟨13316471643350523,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29384435058344504,[6, 2, 7, 10, 1, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29356687336232908,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17625 : CornerProof.Search := .done
def c17626 : Cut := ⟨17626,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8969564293950922),(-2719696793371279,-1359848396685640),(-2152720621883098,-423984721591346)]⟩
def f17626 : AnnotatedLeaf := [⟨⟨3240595372823340,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨43473361298762992,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨25343637366341602,[6, 2, 7, 10, 1, 11, 12, 4, 0]⟩,.terminal⟩]
def t17626 : CornerProof.Search := .done
def c17665 : Cut := ⟨17665,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f17665 : AnnotatedLeaf := [⟨⟨12363581901357829,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11917756954913326,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47776255181656780,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t17665 : CornerProof.Search := .done
def cuts : List Cut := [c17522,c17581,c17592,c17594,c17595,c17596,c17597,c17599,c17602,c17605,c17606,c17615,c17619,c17620,c17621,c17625,c17626,c17665]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17522,t17522,c17522.box),(f17581,t17581,c17581.box),(f17592,t17592,c17592.box),(f17594,t17594,c17594.box),(f17595,t17595,c17595.box),(f17596,t17596,c17596.box),(f17597,t17597,c17597.box),(f17599,t17599,c17599.box),(f17602,t17602,c17602.box),(f17605,t17605,c17605.box),(f17606,t17606,c17606.box),(f17615,t17615,c17615.box),(f17619,t17619,c17619.box),(f17620,t17620,c17620.box),(f17621,t17621,c17621.box),(f17625,t17625,c17625.box),(f17626,t17626,c17626.box),(f17665,t17665,c17665.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17522 : FifthStrict.CornerKernel.rawCheck f17522 t17522 c17522.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17522 : StrictCut c17522 := physical c17522 f17522 t17522 check17522
theorem check17581 : FifthStrict.CornerKernel.rawCheck f17581 t17581 c17581.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17581 : StrictCut c17581 := physical c17581 f17581 t17581 check17581
theorem check17592 : FifthStrict.CornerKernel.rawCheck f17592 t17592 c17592.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17592 : StrictCut c17592 := physical c17592 f17592 t17592 check17592
theorem check17594 : FifthStrict.CornerKernel.rawCheck f17594 t17594 c17594.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17594 : StrictCut c17594 := physical c17594 f17594 t17594 check17594
theorem check17595 : FifthStrict.CornerKernel.rawCheck f17595 t17595 c17595.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17595 : StrictCut c17595 := physical c17595 f17595 t17595 check17595
theorem check17596 : FifthStrict.CornerKernel.rawCheck f17596 t17596 c17596.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17596 : StrictCut c17596 := physical c17596 f17596 t17596 check17596
theorem check17597 : FifthStrict.CornerKernel.rawCheck f17597 t17597 c17597.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17597 : StrictCut c17597 := physical c17597 f17597 t17597 check17597
theorem check17599 : FifthStrict.CornerKernel.rawCheck f17599 t17599 c17599.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17599 : StrictCut c17599 := physical c17599 f17599 t17599 check17599
theorem check17602 : FifthStrict.CornerKernel.rawCheck f17602 t17602 c17602.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17602 : StrictCut c17602 := physical c17602 f17602 t17602 check17602
theorem check17605 : FifthStrict.CornerKernel.rawCheck f17605 t17605 c17605.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17605 : StrictCut c17605 := physical c17605 f17605 t17605 check17605
theorem check17606 : FifthStrict.CornerKernel.rawCheck f17606 t17606 c17606.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17606 : StrictCut c17606 := physical c17606 f17606 t17606 check17606
theorem check17615 : FifthStrict.CornerKernel.rawCheck f17615 t17615 c17615.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17615 : StrictCut c17615 := physical c17615 f17615 t17615 check17615
theorem check17619 : FifthStrict.CornerKernel.rawCheck f17619 t17619 c17619.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17619 : StrictCut c17619 := physical c17619 f17619 t17619 check17619
theorem check17620 : FifthStrict.CornerKernel.rawCheck f17620 t17620 c17620.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17620 : StrictCut c17620 := physical c17620 f17620 t17620 check17620
theorem check17621 : FifthStrict.CornerKernel.rawCheck f17621 t17621 c17621.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17621 : StrictCut c17621 := physical c17621 f17621 t17621 check17621
theorem check17625 : FifthStrict.CornerKernel.rawCheck f17625 t17625 c17625.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17625 : StrictCut c17625 := physical c17625 f17625 t17625 check17625
theorem check17626 : FifthStrict.CornerKernel.rawCheck f17626 t17626 c17626.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17626 : StrictCut c17626 := physical c17626 f17626 t17626 check17626
theorem check17665 : FifthStrict.CornerKernel.rawCheck f17665 t17665 c17665.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17665 : StrictCut c17665 := physical c17665 f17665 t17665 check17665
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17522
  · exact area17581
  · exact area17592
  · exact area17594
  · exact area17595
  · exact area17596
  · exact area17597
  · exact area17599
  · exact area17602
  · exact area17605
  · exact area17606
  · exact area17615
  · exact area17619
  · exact area17620
  · exact area17621
  · exact area17625
  · exact area17626
  · exact area17665
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0293
