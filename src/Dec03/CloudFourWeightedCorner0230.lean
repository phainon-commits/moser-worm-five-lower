import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0230
def c4358 : Cut := ⟨4358,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4358 : AnnotatedLeaf := [⟨⟨17674194215729813,[9, 0, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨54383399822198122,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4358 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c4710 : Cut := ⟨4710,[(0,1179039625338073),(123799160660497704,124683440379501259),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8341792409797000,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4710 : AnnotatedLeaf := [⟨⟨40415074345219354,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31642519692708581,[0, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4710 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c5417 : Cut := ⟨5417,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f5417 : AnnotatedLeaf := [⟨⟨17470049935731186,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨54587544102196749,[2, 7, 10, 1, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t5417 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c5694 : Cut := ⟨5694,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5694 : AnnotatedLeaf := [⟨⟨23481340651173962,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48576253386753973,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5694 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c6115 : Cut := ⟨6115,[(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7938157293193922),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f6115 : AnnotatedLeaf := [⟨⟨16083522034709019,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨55974072003218916,[6, 2, 7, 10, 1, 3, 8, 4, 0, 9]⟩,.terminal⟩]
def t6115 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c6144 : Cut := ⟨6144,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8072702332061615,-7803612254326228),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f6144 : AnnotatedLeaf := [⟨⟨16083522034709019,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨55974072003218916,[6, 2, 7, 10, 1, 3, 8, 4, 0, 9]⟩,.terminal⟩]
def t6144 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c6155 : Cut := ⟨6155,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6155 : AnnotatedLeaf := [⟨⟨48126607442716245,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23930986595211690,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6155 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c6385 : Cut := ⟨6385,[(70152857707615368,70742377520284405),(344869090411386463,345311230270888240),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f6385 : AnnotatedLeaf := [⟨⟨13526259415373077,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨58531334622554858,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6385 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c4358,c4710,c5417,c5694,c6115,c6144,c6155,c6385]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4358,t4358,c4358.box),(f4710,t4710,c4710.box),(f5417,t5417,c5417.box),(f5694,t5694,c5694.box),(f6115,t6115,c6115.box),(f6144,t6144,c6144.box),(f6155,t6155,c6155.box),(f6385,t6385,c6385.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4358 : FifthStrict.CornerKernel.rawCheck f4358 t4358 c4358.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4358 : StrictCut c4358 := physical c4358 f4358 t4358 check4358
theorem check4710 : FifthStrict.CornerKernel.rawCheck f4710 t4710 c4710.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4710 : StrictCut c4710 := physical c4710 f4710 t4710 check4710
theorem check5417 : FifthStrict.CornerKernel.rawCheck f5417 t5417 c5417.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5417 : StrictCut c5417 := physical c5417 f5417 t5417 check5417
theorem check5694 : FifthStrict.CornerKernel.rawCheck f5694 t5694 c5694.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5694 : StrictCut c5694 := physical c5694 f5694 t5694 check5694
theorem check6115 : FifthStrict.CornerKernel.rawCheck f6115 t6115 c6115.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6115 : StrictCut c6115 := physical c6115 f6115 t6115 check6115
theorem check6144 : FifthStrict.CornerKernel.rawCheck f6144 t6144 c6144.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6144 : StrictCut c6144 := physical c6144 f6144 t6144 check6144
theorem check6155 : FifthStrict.CornerKernel.rawCheck f6155 t6155 c6155.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6155 : StrictCut c6155 := physical c6155 f6155 t6155 check6155
theorem check6385 : FifthStrict.CornerKernel.rawCheck f6385 t6385 c6385.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6385 : StrictCut c6385 := physical c6385 f6385 t6385 check6385
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4358
  · exact area4710
  · exact area5417
  · exact area5694
  · exact area6115
  · exact area6144
  · exact area6155
  · exact area6385
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0230
