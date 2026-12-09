import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0318
def c10294 : Cut := ⟨10294,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9065518347899648),(-4079545190056918,-2719696793371279),(-2152720621883098,-484694685720181)]⟩
def f10294 : AnnotatedLeaf := [⟨⟨14917794310374564,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24484947147603989,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6868792873913529,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25786059706035853,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t10294 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done .done))
def c10344 : Cut := ⟨10344,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10344 : AnnotatedLeaf := [⟨⟨13885905208284651,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12325892236490303,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5444022278353176,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40401774314799804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10344 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c10355 : Cut := ⟨10355,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10355 : AnnotatedLeaf := [⟨⟨4616826535128459,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18933765787371594,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26076067382744510,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22430934332683371,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10355 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c10512 : Cut := ⟨10512,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f10512 : AnnotatedLeaf := [⟨⟨12873986363979192,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21467505493364231,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22523798340826968,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15192303839757543,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t10512 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c10526 : Cut := ⟨10526,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10526 : AnnotatedLeaf := [⟨⟨7903699307792487,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15000761553264261,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2446751631908110,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46706381544963077,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t10526 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c10564 : Cut := ⟨10564,[(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f10564 : AnnotatedLeaf := [⟨⟨66789293863622147,[4, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1871976307304009,[2, 3, 1, 11, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨762173779848884,[4, 0, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2634150087152894,[4, 12, 0, 2, 3, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t10564 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) .done)
def c10848 : Cut := ⟨10848,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(205152894808824767,212227132560853208),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f10848 : AnnotatedLeaf := [⟨⟨18472873814632367,[0, 6, 7, 9, 8, 3, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28326901120266492,[11, 2, 8, 3, 5]⟩,.terminal⟩,⟨⟨14967747372750229,[0, 6, 2, 9, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨10290071730278847,[0, 7, 9, 8, 3, 5]⟩,.terminal⟩]
def t10848 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done .done) .done)
def c11069 : Cut := ⟨11069,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11069 : AnnotatedLeaf := [⟨⟨9715402401820800,[9, 6, 2, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨43486379267175246,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15508296349567406,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨3347516019364482,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t11069 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c10294,c10344,c10355,c10512,c10526,c10564,c10848,c11069]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10294,t10294,c10294.box),(f10344,t10344,c10344.box),(f10355,t10355,c10355.box),(f10512,t10512,c10512.box),(f10526,t10526,c10526.box),(f10564,t10564,c10564.box),(f10848,t10848,c10848.box),(f11069,t11069,c11069.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10294 : FifthStrict.CornerKernel.rawCheck f10294 t10294 c10294.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10294 : StrictCut c10294 := physical c10294 f10294 t10294 check10294
theorem check10344 : FifthStrict.CornerKernel.rawCheck f10344 t10344 c10344.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10344 : StrictCut c10344 := physical c10344 f10344 t10344 check10344
theorem check10355 : FifthStrict.CornerKernel.rawCheck f10355 t10355 c10355.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10355 : StrictCut c10355 := physical c10355 f10355 t10355 check10355
theorem check10512 : FifthStrict.CornerKernel.rawCheck f10512 t10512 c10512.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10512 : StrictCut c10512 := physical c10512 f10512 t10512 check10512
theorem check10526 : FifthStrict.CornerKernel.rawCheck f10526 t10526 c10526.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10526 : StrictCut c10526 := physical c10526 f10526 t10526 check10526
theorem check10564 : FifthStrict.CornerKernel.rawCheck f10564 t10564 c10564.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10564 : StrictCut c10564 := physical c10564 f10564 t10564 check10564
theorem check10848 : FifthStrict.CornerKernel.rawCheck f10848 t10848 c10848.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10848 : StrictCut c10848 := physical c10848 f10848 t10848 check10848
theorem check11069 : FifthStrict.CornerKernel.rawCheck f11069 t11069 c11069.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11069 : StrictCut c11069 := physical c11069 f11069 t11069 check11069
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10294
  · exact area10344
  · exact area10355
  · exact area10512
  · exact area10526
  · exact area10564
  · exact area10848
  · exact area11069
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0318
