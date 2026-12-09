import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0185
def c33513 : Cut := ⟨33513,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]⟩
def f33513 : AnnotatedLeaf := [⟨⟨10457357902408727,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19497622225325903,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17426039895481394,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17018558812882929,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7658015201828981,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33513 : CornerProof.Search := (.branch (0,3) .done .done)
def c33579 : Cut := ⟨33579,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33579 : AnnotatedLeaf := [⟨⟨6161644722068029,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13312196407555130,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5476561686380854,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30914641219576716,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16192550002347205,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33579 : CornerProof.Search := (.branch (1,3) .done .done)
def c33624 : Cut := ⟨33624,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2690900777353873,-2152720621883098)]⟩
def f33624 : AnnotatedLeaf := [⟨⟨3316831806152905,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9141609509879037,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.rotate 5 .terminal)⟩,⟨⟨6274817586630464,[4, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26074595822559067,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27249739312706459,[0, 9, 6, 2, 7, 10, 1, 11, 8, 3, 5, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t33624 : CornerProof.Search := (.branch (0,1) .done .done)
def c34022 : Cut := ⟨34022,[(70742377520284405,75458536021636699),(346637649849393573,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-12798768251809167,-8610882487532389),(0,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f34022 : AnnotatedLeaf := [⟨⟨27915083251370855,[2, 7, 10, 1, 11, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16895221071759940,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1569910802911397,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18976546885355070,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6700832026530672,[2, 10, 1, 11, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t34022 : CornerProof.Search := (.branch (0,1) .done .done)
def c34286 : Cut := ⟨34286,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10618321308892156,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f34286 : AnnotatedLeaf := [⟨⟨10674543021661150,[0, 9, 8, 5, 3, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨391768780103305,[0, 9, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨22354803034624103,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨16851080246976968,[0, 9, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21785398954562408,[0, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t34286 : CornerProof.Search := (.branch (2,3) .done .done)
def c34678 : Cut := ⟨34678,[(61310060517579817,62489100142917890),(307729342213237151,311266461089251372),(0,7074237752028440),(5439393586742556,5779355685913965),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-8610882487532389,-7129522469300665),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34678 : AnnotatedLeaf := [⟨⟨22899660767334372,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11602217531337017,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415865731937573,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29789987116477413,[0, 9, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5349862890841559,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t34678 : CornerProof.Search := (.branch (1,3) .done .done)
def c2424 : Cut := ⟨2424,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13652974279755843,-12916323731298583),(-19037877553598949,-13598483966856393),(-16168120100067745,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f2424 : AnnotatedLeaf := [⟨⟨25155690696921926,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨4675280947773438,[9, 5, 6, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1606105042560167,[0, 9, 5, 6, 1, 11, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8980813772436122,[0, 9, 5, 6, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26772259078586690,[0, 9, 5, 6, 10, 1, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4867444499649591,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2424 : CornerProof.Search := (.branch (1,0) .done .done)
def c2432 : Cut := ⟨2432,[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2432 : AnnotatedLeaf := [⟨⟨19806582922763980,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6173739877457672,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3467669895694906,[0, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4865123313240292,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19862602225751322,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17881875803019761,[0, 8, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t2432 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c33513,c33579,c33624,c34022,c34286,c34678,c2424,c2432]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33513,t33513,c33513.box),(f33579,t33579,c33579.box),(f33624,t33624,c33624.box),(f34022,t34022,c34022.box),(f34286,t34286,c34286.box),(f34678,t34678,c34678.box),(f2424,t2424,c2424.box),(f2432,t2432,c2432.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33513 : FifthStrict.CornerKernel.rawCheck f33513 t33513 c33513.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33513 : StrictCut c33513 := physical c33513 f33513 t33513 check33513
theorem check33579 : FifthStrict.CornerKernel.rawCheck f33579 t33579 c33579.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33579 : StrictCut c33579 := physical c33579 f33579 t33579 check33579
theorem check33624 : FifthStrict.CornerKernel.rawCheck f33624 t33624 c33624.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33624 : StrictCut c33624 := physical c33624 f33624 t33624 check33624
theorem check34022 : FifthStrict.CornerKernel.rawCheck f34022 t34022 c34022.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34022 : StrictCut c34022 := physical c34022 f34022 t34022 check34022
theorem check34286 : FifthStrict.CornerKernel.rawCheck f34286 t34286 c34286.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34286 : StrictCut c34286 := physical c34286 f34286 t34286 check34286
theorem check34678 : FifthStrict.CornerKernel.rawCheck f34678 t34678 c34678.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34678 : StrictCut c34678 := physical c34678 f34678 t34678 check34678
theorem check2424 : FifthStrict.CornerKernel.rawCheck f2424 t2424 c2424.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2424 : StrictCut c2424 := physical c2424 f2424 t2424 check2424
theorem check2432 : FifthStrict.CornerKernel.rawCheck f2432 t2432 c2432.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2432 : StrictCut c2432 := physical c2432 f2432 t2432 check2432
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33513
  · exact area33579
  · exact area33624
  · exact area34022
  · exact area34286
  · exact area34678
  · exact area2424
  · exact area2432
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0185
