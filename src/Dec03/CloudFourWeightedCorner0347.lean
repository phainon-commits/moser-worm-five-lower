import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0347
def c26992 : Cut := ⟨26992,[(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-12807107477167176,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26992 : AnnotatedLeaf := [⟨⟨16990175021370838,[6, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨12530374237901811,[6, 7, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15093119356717384,[6, 7, 10, 1, 8, 4, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27443925421937901,[2, 1, 8, 4, 12, 0, 5]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t26992 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c26994 : Cut := ⟨26994,[(56593902016227524,58951981266903670),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26994 : AnnotatedLeaf := [⟨⟨13185210750733970,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16378608907106222,[0, 5, 6, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6417270478069459,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨36076503902018282,[0, 9, 2, 1, 8, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26994 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c27009 : Cut := ⟨27009,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27009 : AnnotatedLeaf := [⟨⟨23451986140197154,[4, 0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12684595096410891,[4, 0, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9769596063375194,[4, 0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26151416737944695,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27009 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c27097 : Cut := ⟨27097,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f27097 : AnnotatedLeaf := [⟨⟨15472883732507944,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨6152787264646486,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9917382658072663,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40514540382700841,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t27097 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def c27135 : Cut := ⟨27135,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27135 : AnnotatedLeaf := [⟨⟨20516805844204672,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34253031432886671,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6959326395350752,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10328430365485839,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t27135 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done .done))
def c27136 : Cut := ⟨27136,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27136 : AnnotatedLeaf := [⟨⟨6189565088013122,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7311295236939823,[6, 2, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨41216810225756216,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17339923487218772,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27136 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c27166 : Cut := ⟨27166,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27166 : AnnotatedLeaf := [⟨⟨22092826266399358,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6101116847479328,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23525150443369924,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20338500480679324,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t27166 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c27332 : Cut := ⟨27332,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27332 : AnnotatedLeaf := [⟨⟨41176143194683435,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12533615040724041,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13629177691670381,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4718658110850077,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t27332 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c26992,c26994,c27009,c27097,c27135,c27136,c27166,c27332]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26992,t26992,c26992.box),(f26994,t26994,c26994.box),(f27009,t27009,c27009.box),(f27097,t27097,c27097.box),(f27135,t27135,c27135.box),(f27136,t27136,c27136.box),(f27166,t27166,c27166.box),(f27332,t27332,c27332.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26992 : FifthStrict.CornerKernel.rawCheck f26992 t26992 c26992.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26992 : StrictCut c26992 := physical c26992 f26992 t26992 check26992
theorem check26994 : FifthStrict.CornerKernel.rawCheck f26994 t26994 c26994.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26994 : StrictCut c26994 := physical c26994 f26994 t26994 check26994
theorem check27009 : FifthStrict.CornerKernel.rawCheck f27009 t27009 c27009.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27009 : StrictCut c27009 := physical c27009 f27009 t27009 check27009
theorem check27097 : FifthStrict.CornerKernel.rawCheck f27097 t27097 c27097.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27097 : StrictCut c27097 := physical c27097 f27097 t27097 check27097
theorem check27135 : FifthStrict.CornerKernel.rawCheck f27135 t27135 c27135.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27135 : StrictCut c27135 := physical c27135 f27135 t27135 check27135
theorem check27136 : FifthStrict.CornerKernel.rawCheck f27136 t27136 c27136.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27136 : StrictCut c27136 := physical c27136 f27136 t27136 check27136
theorem check27166 : FifthStrict.CornerKernel.rawCheck f27166 t27166 c27166.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27166 : StrictCut c27166 := physical c27166 f27166 t27166 check27166
theorem check27332 : FifthStrict.CornerKernel.rawCheck f27332 t27332 c27332.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27332 : StrictCut c27332 := physical c27332 f27332 t27332 check27332
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26992
  · exact area26994
  · exact area27009
  · exact area27097
  · exact area27135
  · exact area27136
  · exact area27166
  · exact area27332
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0347
