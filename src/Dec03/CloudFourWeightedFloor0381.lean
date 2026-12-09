import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0381
def c33580 : Cut := ⟨33580,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33580 : AnnotatedLeaf := [⟨⟨15365935547733592,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨24299951596760189,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨32391706893434154,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩]
def t33580 : CornerProof.Search := .done
def c33583 : Cut := ⟨33583,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6727251943384680,-6458161865649292),(-8159090380113836,-7479166181771017),(-8072702332061615,-7803612254326228),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33583 : AnnotatedLeaf := [⟨⟨5937288292879052,[6, 2, 1, 11, 3, 5, 4, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨12333840345561715,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨53786465399487167,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 7 true (.side 12 true) .terminal .terminal))⟩]
def t33583 : CornerProof.Search := .done
def c33586 : Cut := ⟨33586,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-6727251943384680,-6458161865649292),(-12238635570170754,-10878787173485114),(-7803612254326228,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f33586 : AnnotatedLeaf := [⟨⟨20057568457939744,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨20147747816302270,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31852277763685920,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t33586 : CornerProof.Search := .done
def c33590 : Cut := ⟨33590,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-10225422953944712,-9687242798473938),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f33590 : AnnotatedLeaf := [⟨⟨22255441016765353,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19200589365544112,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30601563655618469,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33590 : CornerProof.Search := .done
def c33591 : Cut := ⟨33591,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-5381801554707744,-4843621399236970),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33591 : AnnotatedLeaf := [⟨⟨23045878812177037,[0, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11544927204448439,[0, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37466788021302458,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t33591 : CornerProof.Search := .done
def c33592 : Cut := ⟨33592,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-10225422953944712),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f33592 : AnnotatedLeaf := [⟨⟨22255441016765353,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19200589365544112,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30601563655618469,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33592 : CornerProof.Search := .done
def c33597 : Cut := ⟨33597,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-9650378853940074,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2889677842956984,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f33597 : AnnotatedLeaf := [⟨⟨20109234113152908,[12, 0, 6, 2, 1, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨28942069987107991,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨23006289937667035,[12, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t33597 : CornerProof.Search := .done
def c33601 : Cut := ⟨33601,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f33601 : AnnotatedLeaf := [⟨⟨54405143417371849,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨956638491944976,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨16695812128611110,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33601 : CornerProof.Search := .done
def c33605 : Cut := ⟨33605,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33605 : AnnotatedLeaf := [⟨⟨14107265704823601,[0, 9, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20175750982612478,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37774577350491855,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33605 : CornerProof.Search := .done
def c33615 : Cut := ⟨33615,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9693679703349344),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]⟩
def f33615 : AnnotatedLeaf := [⟨⟨20691290930266911,[2, 10, 1, 8, 12, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨37697569976204274,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13668733131456749,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33615 : CornerProof.Search := .done
def c33616 : Cut := ⟨33616,[(72510936958291515,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,6189958033024885),(-10878787173485114,-10538825074313705),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2379734694199870,-1699810495857050),(-2152720621883098,-1883630544147711)]⟩
def f33616 : AnnotatedLeaf := [⟨⟨9394389207088751,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7109676078520363,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨55553528752318820,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33616 : CornerProof.Search := .done
def c33617 : Cut := ⟨33617,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33617 : AnnotatedLeaf := [⟨⟨375390377208860,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46950294097529647,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24731909563189427,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t33617 : CornerProof.Search := .done
def c33619 : Cut := ⟨33619,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-6119317785085377,-5439393586742557),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2690900777353873,-2152720621883098)]⟩
def f33619 : AnnotatedLeaf := [⟨⟨11991705988811104,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18666199386128338,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41399688662988492,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33619 : CornerProof.Search := .done
def c33620 : Cut := ⟨33620,[(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-8610882487532389,-8341792409797002),(-5779355685913967,-5439393586742557),(-10494513031680099,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f33620 : AnnotatedLeaf := [⟨⟨17488421595791908,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10177123397179434,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44392049044956592,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33620 : CornerProof.Search := .done
def c33622 : Cut := ⟨33622,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-6799241983428197,-6119317785085377),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-1076360310941549)]⟩
def f33622 : AnnotatedLeaf := [⟨⟨17488421595791908,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨10177123397179434,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44392049044956592,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33622 : CornerProof.Search := .done
def c33626 : Cut := ⟨33626,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-6799241983428197,-6119317785085377),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f33626 : AnnotatedLeaf := [⟨⟨22584604429786250,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨14974779977755549,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34498209630386136,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33626 : CornerProof.Search := .done
def c33629 : Cut := ⟨33629,[(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8610882487532388,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f33629 : AnnotatedLeaf := [⟨⟨39451552335431123,[8, 5, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5958080145413438,[8, 9, 10, 1, 4]⟩,.terminal⟩,⟨⟨26647961557083374,[8, 9, 6, 1, 11, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t33629 : CornerProof.Search := .done
def c33633 : Cut := ⟨33633,[(4716158501352293,9432317002704587),(445676978377791737,449214097253805957),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13185413809033969),(-16318180760227671,-13598483966856393),(12916323731298582,14976152026403626),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f33633 : AnnotatedLeaf := [⟨⟨8015900123315049,[4, 2, 0, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10912125484057889,[0, 1, 11, 7, 4, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨53129568430554997,[4, 12, 0, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t33633 : CornerProof.Search := .done
def cuts : List Cut := [c33580,c33583,c33586,c33590,c33591,c33592,c33597,c33601,c33605,c33615,c33616,c33617,c33619,c33620,c33622,c33626,c33629,c33633]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33580,t33580,c33580.box),(f33583,t33583,c33583.box),(f33586,t33586,c33586.box),(f33590,t33590,c33590.box),(f33591,t33591,c33591.box),(f33592,t33592,c33592.box),(f33597,t33597,c33597.box),(f33601,t33601,c33601.box),(f33605,t33605,c33605.box),(f33615,t33615,c33615.box),(f33616,t33616,c33616.box),(f33617,t33617,c33617.box),(f33619,t33619,c33619.box),(f33620,t33620,c33620.box),(f33622,t33622,c33622.box),(f33626,t33626,c33626.box),(f33629,t33629,c33629.box),(f33633,t33633,c33633.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33580 : FifthStrict.CornerKernel.rawCheck f33580 t33580 c33580.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33580 : StrictCut c33580 := physical c33580 f33580 t33580 check33580
theorem check33583 : FifthStrict.CornerKernel.rawCheck f33583 t33583 c33583.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33583 : StrictCut c33583 := physical c33583 f33583 t33583 check33583
theorem check33586 : FifthStrict.CornerKernel.rawCheck f33586 t33586 c33586.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33586 : StrictCut c33586 := physical c33586 f33586 t33586 check33586
theorem check33590 : FifthStrict.CornerKernel.rawCheck f33590 t33590 c33590.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33590 : StrictCut c33590 := physical c33590 f33590 t33590 check33590
theorem check33591 : FifthStrict.CornerKernel.rawCheck f33591 t33591 c33591.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33591 : StrictCut c33591 := physical c33591 f33591 t33591 check33591
theorem check33592 : FifthStrict.CornerKernel.rawCheck f33592 t33592 c33592.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33592 : StrictCut c33592 := physical c33592 f33592 t33592 check33592
theorem check33597 : FifthStrict.CornerKernel.rawCheck f33597 t33597 c33597.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33597 : StrictCut c33597 := physical c33597 f33597 t33597 check33597
theorem check33601 : FifthStrict.CornerKernel.rawCheck f33601 t33601 c33601.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33601 : StrictCut c33601 := physical c33601 f33601 t33601 check33601
theorem check33605 : FifthStrict.CornerKernel.rawCheck f33605 t33605 c33605.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33605 : StrictCut c33605 := physical c33605 f33605 t33605 check33605
theorem check33615 : FifthStrict.CornerKernel.rawCheck f33615 t33615 c33615.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33615 : StrictCut c33615 := physical c33615 f33615 t33615 check33615
theorem check33616 : FifthStrict.CornerKernel.rawCheck f33616 t33616 c33616.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33616 : StrictCut c33616 := physical c33616 f33616 t33616 check33616
theorem check33617 : FifthStrict.CornerKernel.rawCheck f33617 t33617 c33617.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33617 : StrictCut c33617 := physical c33617 f33617 t33617 check33617
theorem check33619 : FifthStrict.CornerKernel.rawCheck f33619 t33619 c33619.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33619 : StrictCut c33619 := physical c33619 f33619 t33619 check33619
theorem check33620 : FifthStrict.CornerKernel.rawCheck f33620 t33620 c33620.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33620 : StrictCut c33620 := physical c33620 f33620 t33620 check33620
theorem check33622 : FifthStrict.CornerKernel.rawCheck f33622 t33622 c33622.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33622 : StrictCut c33622 := physical c33622 f33622 t33622 check33622
theorem check33626 : FifthStrict.CornerKernel.rawCheck f33626 t33626 c33626.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33626 : StrictCut c33626 := physical c33626 f33626 t33626 check33626
theorem check33629 : FifthStrict.CornerKernel.rawCheck f33629 t33629 c33629.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33629 : StrictCut c33629 := physical c33629 f33629 t33629 check33629
theorem check33633 : FifthStrict.CornerKernel.rawCheck f33633 t33633 c33633.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33633 : StrictCut c33633 := physical c33633 f33633 t33633 check33633
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33580
  · exact area33583
  · exact area33586
  · exact area33590
  · exact area33591
  · exact area33592
  · exact area33597
  · exact area33601
  · exact area33605
  · exact area33615
  · exact area33616
  · exact area33617
  · exact area33619
  · exact area33620
  · exact area33622
  · exact area33626
  · exact area33629
  · exact area33633
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0381
