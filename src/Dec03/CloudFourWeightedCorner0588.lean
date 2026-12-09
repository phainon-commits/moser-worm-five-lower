import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0588
def c26812 : Cut := ⟨26812,[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f26812 : AnnotatedLeaf := [⟨⟨22650349900051294,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5704692492578133,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14680703626376430,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5988649420773875,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23033198598148202,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t26812 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))
def c26827 : Cut := ⟨26827,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26827 : AnnotatedLeaf := [⟨⟨5972020407556015,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4849437311766957,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14480101280035847,[0, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42180027473138478,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4576007565430636,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t26827 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)
def c26838 : Cut := ⟨26838,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26838 : AnnotatedLeaf := [⟨⟨21252006017409137,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨20911120202932556,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4468100597782898,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21963202653118064,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3463164566685278,[2, 10, 11, 4, 5, 12, 0, 6]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩]
def t26838 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c26970 : Cut := ⟨26970,[(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]⟩
def f26970 : AnnotatedLeaf := [⟨⟨11175889496787556,[0, 9, 6, 2, 10, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨12448390722815533,[0, 2, 10, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨24056795983867775,[0, 2, 10, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5803543843972629,[0, 9, 6, 7, 10, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨18572973990484441,[0, 9, 2, 10, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t26970 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))
def c26984 : Cut := ⟨26984,[(66026219018932111,75458536021636699),(339563412097365133,360786125353450453),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-5439393586742557),(-12916323731298583,-5129526476829076),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]⟩
def f26984 : AnnotatedLeaf := [⟨⟨10875034269872429,[2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6156152420192864,[2, 10, 1, 5, 9]⟩,.terminal⟩,⟨⟨19442615907995546,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21358951376464438,[2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14224840063402655,[2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26984 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c27041 : Cut := ⟨27041,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,10611356628042660),(-16998104958570491,-16318180760227671),(-6996342021120067,-6458161865649292),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27041 : AnnotatedLeaf := [⟨⟨2625159463778932,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21783888267103402,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23313433414641070,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2760801183199085,[6, 2, 7, 10, 1, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21574311709205445,[4, 0, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t27041 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c27198 : Cut := ⟨27198,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27198 : AnnotatedLeaf := [⟨⟨16056655721059948,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10682727107019195,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨572819610019092,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23208305276049811,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21537086323779887,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27198 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))
def c27416 : Cut := ⟨27416,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27416 : AnnotatedLeaf := [⟨⟨2204330216288100,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨39713756301249869,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨434738380752785,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11071654440016804,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18633114699620376,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27416 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c26812,c26827,c26838,c26970,c26984,c27041,c27198,c27416]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26812,t26812,c26812.box),(f26827,t26827,c26827.box),(f26838,t26838,c26838.box),(f26970,t26970,c26970.box),(f26984,t26984,c26984.box),(f27041,t27041,c27041.box),(f27198,t27198,c27198.box),(f27416,t27416,c27416.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26812 : FifthStrict.CornerKernel.rawCheck f26812 t26812 c26812.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26812 : StrictCut c26812 := physical c26812 f26812 t26812 check26812
theorem check26827 : FifthStrict.CornerKernel.rawCheck f26827 t26827 c26827.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26827 : StrictCut c26827 := physical c26827 f26827 t26827 check26827
theorem check26838 : FifthStrict.CornerKernel.rawCheck f26838 t26838 c26838.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26838 : StrictCut c26838 := physical c26838 f26838 t26838 check26838
theorem check26970 : FifthStrict.CornerKernel.rawCheck f26970 t26970 c26970.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26970 : StrictCut c26970 := physical c26970 f26970 t26970 check26970
theorem check26984 : FifthStrict.CornerKernel.rawCheck f26984 t26984 c26984.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26984 : StrictCut c26984 := physical c26984 f26984 t26984 check26984
theorem check27041 : FifthStrict.CornerKernel.rawCheck f27041 t27041 c27041.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27041 : StrictCut c27041 := physical c27041 f27041 t27041 check27041
theorem check27198 : FifthStrict.CornerKernel.rawCheck f27198 t27198 c27198.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27198 : StrictCut c27198 := physical c27198 f27198 t27198 check27198
theorem check27416 : FifthStrict.CornerKernel.rawCheck f27416 t27416 c27416.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27416 : StrictCut c27416 := physical c27416 f27416 t27416 check27416
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26812
  · exact area26827
  · exact area26838
  · exact area26970
  · exact area26984
  · exact area27041
  · exact area27198
  · exact area27416
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0588
