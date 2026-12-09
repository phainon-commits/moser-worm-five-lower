import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0486
def c15388 : Cut := ⟨15388,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15388 : AnnotatedLeaf := [⟨⟨8070390508272095,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10758797228181125,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨53228406301474714,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t15388 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c15444 : Cut := ⟨15444,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15444 : AnnotatedLeaf := [⟨⟨624059332793899,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36146928887148093,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35286605817985943,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15444 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c16063 : Cut := ⟨16063,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f16063 : AnnotatedLeaf := [⟨⟨9746746220501454,[12, 0, 9, 6, 2, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨28132433138208409,[12, 0, 9, 6, 2, 1, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨34178414679218071,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t16063 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c16064 : Cut := ⟨16064,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16064 : AnnotatedLeaf := [⟨⟨10740438960092455,[2, 10, 1, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨41790392060431461,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19526763017404018,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t16064 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c16286 : Cut := ⟨16286,[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,21222713256085320),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,8159090380113834),(-4305441243766195,0)]⟩
def f16286 : AnnotatedLeaf := [⟨⟨19634381413914397,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34999886345466018,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17423326278547519,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16286 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c16362 : Cut := ⟨16362,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f16362 : AnnotatedLeaf := [⟨⟨27785086379752444,[0, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23934882028745381,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20337625629430110,[0, 9, 5, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t16362 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c16422 : Cut := ⟨16422,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f16422 : AnnotatedLeaf := [⟨⟨14627489107860124,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35673855001676002,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21756249928391809,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16422 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c16764 : Cut := ⟨16764,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f16764 : AnnotatedLeaf := [⟨⟨44470785468799922,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23126242678126256,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4460565891001757,[4, 0, 6, 2, 1]⟩,.terminal⟩]
def t16764 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c15388,c15444,c16063,c16064,c16286,c16362,c16422,c16764]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15388,t15388,c15388.box),(f15444,t15444,c15444.box),(f16063,t16063,c16063.box),(f16064,t16064,c16064.box),(f16286,t16286,c16286.box),(f16362,t16362,c16362.box),(f16422,t16422,c16422.box),(f16764,t16764,c16764.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15388 : FifthStrict.CornerKernel.rawCheck f15388 t15388 c15388.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15388 : StrictCut c15388 := physical c15388 f15388 t15388 check15388
theorem check15444 : FifthStrict.CornerKernel.rawCheck f15444 t15444 c15444.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15444 : StrictCut c15444 := physical c15444 f15444 t15444 check15444
theorem check16063 : FifthStrict.CornerKernel.rawCheck f16063 t16063 c16063.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16063 : StrictCut c16063 := physical c16063 f16063 t16063 check16063
theorem check16064 : FifthStrict.CornerKernel.rawCheck f16064 t16064 c16064.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16064 : StrictCut c16064 := physical c16064 f16064 t16064 check16064
theorem check16286 : FifthStrict.CornerKernel.rawCheck f16286 t16286 c16286.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16286 : StrictCut c16286 := physical c16286 f16286 t16286 check16286
theorem check16362 : FifthStrict.CornerKernel.rawCheck f16362 t16362 c16362.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16362 : StrictCut c16362 := physical c16362 f16362 t16362 check16362
theorem check16422 : FifthStrict.CornerKernel.rawCheck f16422 t16422 c16422.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16422 : StrictCut c16422 := physical c16422 f16422 t16422 check16422
theorem check16764 : FifthStrict.CornerKernel.rawCheck f16764 t16764 c16764.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16764 : StrictCut c16764 := physical c16764 f16764 t16764 check16764
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15388
  · exact area15444
  · exact area16063
  · exact area16064
  · exact area16286
  · exact area16362
  · exact area16422
  · exact area16764
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0486
