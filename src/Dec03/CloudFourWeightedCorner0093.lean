import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0093
def c7884 : Cut := ⟨7884,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(9235822147952648,12916323731298582),(-8159090380113836,-5439393586742557),(373597007808444,4305441243766194)]⟩
def f7884 : AnnotatedLeaf := [⟨⟨1044465962495698,[5, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16349323259737327,[4, 9, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10608514774746751,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44055290040948157,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t7884 : CornerProof.Search := (.branch (1,0) .done .done)
def c7885 : Cut := ⟨7885,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(9628316259797540,12916323731298582),(-8159090380113836,-5439393586742557),(494745999512532,4305441243766194)]⟩
def f7885 : AnnotatedLeaf := [⟨⟨1044465962495698,[5, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16349323259737327,[4, 9, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10608514774746751,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44055290040948157,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t7885 : CornerProof.Search := (.branch (1,0) .done .done)
def c7895 : Cut := ⟨7895,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7895 : AnnotatedLeaf := [⟨⟨21597134006561919,[4, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12063239207745512,[9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14251031845913937,[5, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24146188977706565,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t7895 : CornerProof.Search := (.branch (2,3) .done .done)
def c8049 : Cut := ⟨8049,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8049 : AnnotatedLeaf := [⟨⟨7863603299839345,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26005671004479533,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7997089776621824,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30191229956987232,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t8049 : CornerProof.Search := (.branch (2,0) .done .done)
def c8075 : Cut := ⟨8075,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8075 : AnnotatedLeaf := [⟨⟨4073517031883689,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37572701155323166,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22651826743091451,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7759549107629628,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8075 : CornerProof.Search := (.branch (2,1) .done .done)
def c8130 : Cut := ⟨8130,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8130 : AnnotatedLeaf := [⟨⟨1035991269896889,[8, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨2976934552785865,[8, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨11894769717701111,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨56149898497544069,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t8130 : CornerProof.Search := (.branch (1,0) .done .done)
def c8143 : Cut := ⟨8143,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8143 : AnnotatedLeaf := [⟨⟨1035991269896889,[8, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨2976934552785865,[8, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨11894769717701111,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨56149898497544069,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t8143 : CornerProof.Search := (.branch (1,0) .done .done)
def c8218 : Cut := ⟨8218,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8218 : AnnotatedLeaf := [⟨⟨1739212065658548,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨5275841439135721,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨38143789725760686,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26898750807372978,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8218 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c7884,c7885,c7895,c8049,c8075,c8130,c8143,c8218]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7884,t7884,c7884.box),(f7885,t7885,c7885.box),(f7895,t7895,c7895.box),(f8049,t8049,c8049.box),(f8075,t8075,c8075.box),(f8130,t8130,c8130.box),(f8143,t8143,c8143.box),(f8218,t8218,c8218.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7884 : FifthStrict.CornerKernel.rawCheck f7884 t7884 c7884.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7884 : StrictCut c7884 := physical c7884 f7884 t7884 check7884
theorem check7885 : FifthStrict.CornerKernel.rawCheck f7885 t7885 c7885.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7885 : StrictCut c7885 := physical c7885 f7885 t7885 check7885
theorem check7895 : FifthStrict.CornerKernel.rawCheck f7895 t7895 c7895.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7895 : StrictCut c7895 := physical c7895 f7895 t7895 check7895
theorem check8049 : FifthStrict.CornerKernel.rawCheck f8049 t8049 c8049.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8049 : StrictCut c8049 := physical c8049 f8049 t8049 check8049
theorem check8075 : FifthStrict.CornerKernel.rawCheck f8075 t8075 c8075.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8075 : StrictCut c8075 := physical c8075 f8075 t8075 check8075
theorem check8130 : FifthStrict.CornerKernel.rawCheck f8130 t8130 c8130.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8130 : StrictCut c8130 := physical c8130 f8130 t8130 check8130
theorem check8143 : FifthStrict.CornerKernel.rawCheck f8143 t8143 c8143.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8143 : StrictCut c8143 := physical c8143 f8143 t8143 check8143
theorem check8218 : FifthStrict.CornerKernel.rawCheck f8218 t8218 c8218.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8218 : StrictCut c8218 := physical c8218 f8218 t8218 check8218
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7884
  · exact area7885
  · exact area7895
  · exact area8049
  · exact area8075
  · exact area8130
  · exact area8143
  · exact area8218
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0093
